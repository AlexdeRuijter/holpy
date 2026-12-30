"""The receiver's side: a valid proof only counts for the network and the imports of the receiver."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from typing import Iterator

import pytest

import holpy.replay.checker as holpy_checker

sys.modules.setdefault("checker", holpy_checker)  # receive.py finds it next to itself when packed

import receive  # noqa: E402
from check import check  # noqa: E402
from make_receiver import make  # noqa: E402
from network import read_network  # noqa: E402
from solve import main as solve_main  # noqa: E402

c = receive.c


def loops(*times: float) -> dict:
    """One event, and a loop with one train for each time."""
    return {"connections": [{"from": "A", "to": "A", "time": t, "trains": 1} for t in times]}


NETWORKS = {
    "one": loops(3, 1),
    "two": loops(3, 2),  # the same conclusion is printed for this one
    "fractions": {"connections": [
        {"from": "a", "to": "b", "time": 7.5, "trains": 1},
        {"from": "b", "to": "a", "time": "-1/3", "trains": 0},
        {"from": "a", "to": "a", "time": 0, "trains": 12},
    ]},
}


@pytest.fixture(scope="module")
def folder(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """The packed tools, and for each network the file with it and a proof."""
    out = tmp_path_factory.mktemp("receiver")
    subprocess.run([sys.executable, str(Path(__file__).parent / "make_receiver.py"),
                    str(out / "receiver.pyz")], check=True, capture_output=True)
    for name, network in NETWORKS.items():
        file = out / f"{name}.json"
        file.write_text(json.dumps(network), encoding="utf-8")
        solve_main(str(file), str(out / "certificate.json"))
        verdict = check(read_network(file), json.loads((out / "certificate.json").read_text()),
                        package=str(out / f"{name}.txt"))
        (out / f"{name}.verdict").write_text(verdict, encoding="utf-8")
    return out


def run(folder: Path, network: str, proof: str, *args: str) -> tuple[int, str]:
    """The packed tools in a Python that sees neither holpy nor any other package."""
    done = subprocess.run(
        [sys.executable, "-I", "-S", "receiver.pyz", f"{network}.json", proof, *args],
        cwd=folder, capture_output=True, text=True, check=False)
    assert not done.stderr
    return done.returncode, done.stdout


@pytest.mark.parametrize(("name", "period"), [("one", "3"), ("two", "3"), ("fractions", "43/6")])
def test_the_proof_for_the_own_network_counts(folder: Path, name: str, period: str) -> None:
    code, text = run(folder, name, f"{name}.txt", "--accept", "hol_light")
    assert code == 0, text
    assert f"VERIFIED: the smallest period of your network is {period}," in text


def test_a_valid_proof_for_another_network_does_not_count(folder: Path) -> None:
    assert (folder / "one.verdict").read_text() == (folder / "two.verdict").read_text()
    for network, proof in [("one", "two"), ("two", "one")]:
        code, text = run(folder, network, f"{proof}.txt", "--accept", "hol_light")
        assert code == 1
        assert "NOT VERIFIED: it is about another network: this_time" in text


def test_both_reports_name_the_same_imports(folder: Path) -> None:
    """check.py asks holpy, and the receiver's tools ask the separate checker."""
    for name in NETWORKS:
        listed = {line.split()[0] for line in (folder / f"{name}.verdict").read_text().splitlines()
                  if "[import:" in line}
        code, text = run(folder, name, f"{name}.txt")
        assert code == 1
        assert listed == set(text.splitlines()[-1].partition("--accept: ")[2].split(", "))


def test_the_receiver_accepts_each_import(folder: Path) -> None:
    code, text = run(folder, "one", "one.txt")
    assert code == 1 and "19 imports that you did not accept" in text
    names = text.splitlines()[-1].partition("--accept: ")[2].split(", ")
    assert len(names) == 19
    all_but_one = [word for name in names[1:] for word in ("--accept", name)]
    code, text = run(folder, "one", "one.txt", *all_but_one)
    assert code == 1 and text.endswith(f"See --accept: {names[0]}\n")
    assert run(folder, "one", "one.txt", *all_but_one, "--accept", names[0])[0] == 0


def test_the_name_of_a_statement_does_not_count(folder: Path) -> None:
    """The claim itself, given under the name of an import that the receiver accepts."""
    *lines, last = (folder / "one.txt").read_text(encoding="utf-8").splitlines()
    word, name, term = last.split()
    assert (word, name) == ("qed", receive.THEOREM)
    end = max(i for i, line in enumerate(lines) if line.startswith("qed "))
    forged = [line for line in lines[end + 1:] if line.split()[0] in ("ty", "tm")]
    forged = [*lines[:end + 1], *forged, f"given import:hol_light real_abs_pos {term}",
              "theorem real_abs_pos", last]
    (folder / "forged.txt").write_text("\n".join(forged), encoding="utf-8")
    code, text = run(folder, "one", "forged.txt", "--accept", "hol_light")
    assert code == 1 and "it takes a statement without proof that these tools do not know" in text


def test_the_conclusion_must_be_the_claim(folder: Path) -> None:
    text = (folder / "one.txt").read_text(encoding="utf-8")
    lines = text.replace(f"qed {receive.THEOREM} ", "qed other ").splitlines()
    small = next(line for line in lines if line.startswith("given axiom trueI "))
    files = {
        "none.txt": (lines, "does not prove a theorem"),
        "true.txt": ([*lines, "theorem trueI", f"qed {receive.THEOREM} {small.split()[3]}"],
                     "it proves something else: true"),
        "broken.txt": ([line for line in lines if not line.startswith("given axiom trueI")],
                       "the checker does not accept it"),
    }
    for name, (content, reason) in files.items():
        (folder / name).write_text("\n".join(content), encoding="utf-8")
        code, out = run(folder, "one", name, "--accept", "hol_light")
        assert code == 1 and reason in out, name


# Definitions ------------------------------------------------------------------------------

@pytest.fixture()
def theories(folder: Path) -> Iterator[tuple[receive.Theory, receive.Theory]]:
    """The receiver's theory, and one of a sender who has declared the same words."""
    import zipfile
    with zipfile.ZipFile(folder / "receiver.pyz") as pack:
        reference = pack.read("reference.txt").decode().splitlines()
    own = receive.own_theory(reference, read_network(folder / "one.json"))
    sent = receive.Theory()
    sent.arity = dict(own.arity)
    sent.constants.update(own.constants)
    sent.definitions.overloaded |= own.definitions.overloaded
    yield own, sent


def always_true(name: str, T: receive.c.Type) -> receive.c.Term:
    """``name x y = true`` with x and y of type ``T``."""
    x, y = c.variable("x", T), c.variable("y", T)
    sign = c.constant(name, c.fun(T, c.fun(T, c.BOOL)))
    return c.equals(c.call(sign, [x, y]), c.constant("true", c.BOOL))


def test_another_meaning_is_refused(theories: tuple[receive.Theory, receive.Theory]) -> None:
    """``<=`` on the reals is only declared in holpy: what holds for it is given."""
    own, sent = theories
    sent.define("define", [always_true("less_eq", receive.REAL)], None, lambda t: t)
    with pytest.raises(receive.Refused, match="defines less_eq in another way"):
        receive.compare_definitions(own, sent)


def test_another_claim_is_refused(theories: tuple[receive.Theory, receive.Theory]) -> None:
    own, sent = theories
    head, *args = c.parts(receive.statement(read_network_of(1), receive.Fraction(0)))
    left = c.call(head, [c.variable(f"x{i}", a.type) for i, a in enumerate(args)])
    sent.define("define", [c.equals(left, c.constant("true", c.BOOL))], None, lambda t: t)
    with pytest.raises(receive.Refused, match="defines smallest_period in another way"):
        receive.compare_definitions(own, sent)


def test_a_type_that_is_only_declared_gets_no_values(
        theories: tuple[receive.Theory, receive.Theory]) -> None:
    own, sent = theories
    sent.declare_constant("only", receive.REAL)
    sent.define("datatype", [receive.REAL, c.constant("only", receive.REAL)],
                lambda T: T, lambda t: t)
    with pytest.raises(receive.Refused, match="defines the type real in another way"):
        receive.compare_definitions(own, sent)


def test_definitions_of_other_things_are_free(
        theories: tuple[receive.Theory, receive.Theory]) -> None:
    own, sent = theories
    new = c.type_constructor("new", ())
    sent.declare_type("new", 0)
    sent.declare_constant("only", new)
    sent.define("datatype", [new, c.constant("only", new)], lambda T: T, lambda t: t)
    sent.define("define", [always_true("less_eq", new)], None, lambda t: t)
    receive.compare_definitions(own, sent)


def read_network_of(size: int) -> receive.Network:
    from network import Connection
    return receive.Network(["A"], [Connection(0, 0, receive.Fraction(1), 1)] * size)


def test_numbers_are_read_back() -> None:
    for text in ("0", "1", "2", "13", "1/2", "231/8", "-1", "-5/2"):
        x = receive.Fraction(text)
        assert receive.number(receive.real(x)) == x


def test_the_same_sources_give_the_same_file(folder: Path, tmp_path: Path) -> None:
    make(tmp_path / "again.pyz")
    assert (tmp_path / "again.pyz").read_bytes() == (folder / "receiver.pyz").read_bytes()
