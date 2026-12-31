"""The statements that :mod:`holpy.reader.library` reads, as Markdown, LaTeX or a web page."""

from __future__ import annotations

import html
import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Sequence

from holpy.reader.latex import Statement, escape
from holpy.reader.library import Meaning, Reader, Shown


@dataclass(frozen=True)
class Entry:
    """Theorems to read together, with a title and a text that a person wrote about them. The text
    is there to be compared with the statements: nothing checks it."""

    theorems: tuple[Shown, ...]
    title: str = ""
    text: str = ""
    label: str = ""


def after(meanings: dict[str, Meaning], keys: Iterable[str]) -> dict[Meaning, int]:
    """``keys`` and all that their definitions use, each after the ones that it is built from.

    The number is the step at which a reader can take it: 1 for a definition that uses no other
    one here, else one more than the highest step of those that it uses.
    """
    steps: dict[str, int] = {}

    def visit(key: str, path: frozenset[str]) -> int:
        if key not in steps:
            path |= {key}  # two definitions can use each other, through a type
            step = 1 + max((visit(u, path) for u in meanings[key].uses if u not in path),
                           default=0)
            steps[key] = step
        return steps[key]

    for key in keys:
        visit(key, frozenset())
    return {meanings[key]: steps[key] for key in sorted(steps, key=steps.__getitem__)}


def let(st: Statement) -> str:
    """The variables and their types, as one formula, or nothing."""
    return r";\quad ".join("%s : %s" % (", ".join(names), T) for names, T in st.variables)


def _words(source: str) -> str:
    return f", {source}" if source else ""


def _math(words: str) -> str:
    """``$x$`` in a text as GitHub writes it."""
    return re.sub(r"\$([^$]+)\$", r"$`\1`$", words)


def markdown(entries: Sequence[Entry], reader: Reader, title: str) -> str:
    """A Markdown document for GitHub, whose formulas are written ``$`…`$``."""
    def m(tex: str) -> str:
        return "$`%s`$" % tex

    def lines(st: Statement) -> list[str]:
        out = [f"Let {m(let(st))}.", ""] if st.variables else []
        if st.assumptions:
            out += ["Assume", "", *(f"{i}. {m(a)}" for i, a in enumerate(st.assumptions, 1)), ""]
        if len(st.parts) > 1:
            out += ["Then" if st.assumptions else "Together", "",
                    *(f"- {m(p)}" for p in st.parts), ""]
        elif st.assumptions:
            out += [f"Then {m(st.conclusion)}.", ""]
        else:
            out += [f"{m(st.conclusion)}", ""]
        return out

    out = [f"# {title}", ""]
    for entry in entries:
        if entry.title:
            out += [f"## {entry.title}", ""]
        if entry.text:
            out += [entry.text, ""]
        for shown in entry.theorems:
            out += [f"### `{shown.key}`{_words(shown.source)}", ""]
            if not shown.proof:
                out += ["Stored without a proof.", ""]
            out += lines(shown.statement)
            says = [reader.glossary[k] for k in shown.uses if reader.glossary[k].says]
            if says:
                out += ["Here", "", *(f"- {m(x.symbol)}: {_math(x.says)}" for x in says), ""]
    used = after(reader.glossary, dict.fromkeys(
        k for e in entries for s in e.theorems for k in s.uses))
    if used:
        out += ["## What the names and symbols mean, from simple to complex", ""]
    for meaning in used:
        out += [f"### `{meaning.key}`", "", f"{m(meaning.symbol)}, "
                + (f"{_math(meaning.says)}, " if meaning.says else "") + meaning.kind, ""]
        if meaning.link:
            out += [f"See [{meaning.link.title}](<{meaning.link.url}>), "
                    f"{_math(meaning.link.words)}.", ""]
        for st in meaning.lines:
            out += lines(st)
        if meaning.note:
            out += ["Mind: " + _math(meaning.note) + "."
                    + (" See " + ", ".join(f"`{b}`" for b in meaning.by) + "."
                       if meaning.by else ""), ""]
    return "\n".join(out)


def latex(entries: Sequence[Entry], reader: Reader, title: str) -> str:
    """A LaTeX document."""
    def text(words: str) -> str:
        return re.sub(r"[\\~^_#$%&{}]", lambda c: {
            "\\": r"\textbackslash{}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}",
        }.get(c.group(), "\\" + c.group()), words)

    def lines(st: Statement) -> list[str]:
        out = [f"Let ${let(st)}$."] if st.variables else []
        if st.assumptions:
            out += ["Assume", r"\begin{enumerate}", *(rf"\item ${a}$" for a in st.assumptions),
                    r"\end{enumerate}"]
        if len(st.parts) > 1:
            out += ["Then" if st.assumptions else "Together", r"\begin{itemize}",
                    *(rf"\item ${p}$" for p in st.parts), r"\end{itemize}"]
        elif st.assumptions:
            out.append(f"Then ${st.conclusion}$.")
        else:
            out.append(f"${st.conclusion}$.")
        return out + [""]

    out = [r"\documentclass{article}", r"\usepackage{amsmath,amssymb}",
           r"\usepackage[margin=25mm]{geometry}", r"\usepackage{hyperref}", r"\setlength{\parindent}{0pt}",
           r"\sloppy\emergencystretch=5em", rf"\title{{{text(title)}}}", r"\date{}",
           r"\begin{document}", r"\maketitle", ""]
    for entry in entries:
        if entry.title:
            out += [rf"\section*{{{text(entry.title)}}}", ""]
        if entry.text:
            out += [text(entry.text), ""]
        for shown in entry.theorems:
            out += [rf"\subsection*{{\texttt{{{escape(shown.key)}}}{text(_words(shown.source))}}}"]
            if not shown.proof:
                out += ["Stored without a proof.", ""]
            out += lines(shown.statement)
            says = [reader.glossary[k] for k in shown.uses if reader.glossary[k].says]
            if says:
                out += ["Here", r"\begin{itemize}",
                        *(rf"\item ${x.symbol}$: {x.says}" for x in says), r"\end{itemize}", ""]
    used = after(reader.glossary, dict.fromkeys(
        k for e in entries for s in e.theorems for k in s.uses))
    if used:
        out += [r"\section*{What the names and symbols mean, from simple to complex}", ""]
    for meaning in used:
        out += [rf"\subsection*{{\texttt{{{escape(meaning.key)}}}}}",
                f"${meaning.symbol}$, "
                + (f"{meaning.says}, " if meaning.says else "") + meaning.kind, ""]
        if meaning.link:
            url = re.sub(r"([%#])", r"\\\1", meaning.link.url)
            out += [rf"See \href{{{url}}}{{{text(meaning.link.title)}}}, {meaning.link.words}.", ""]
        for st in meaning.lines:
            out += lines(st)
        if meaning.note:
            out += [f"Mind: {meaning.note}.", ""]
    return "\n".join([*out, r"\end{document}", ""])


def data(entries: Sequence[Entry], reader: Reader) -> dict:
    """What the web page shows, as plain JSON."""
    def st(s: Statement) -> dict:
        return {"let": [", ".join(names) + " : " + T for names, T in s.variables],
                "assume": list(s.assumptions), "then": list(s.parts) or [s.conclusion]}

    used = after(reader.glossary, dict.fromkeys(
        k for e in entries for s in e.theorems for k in s.uses))
    return {
        "entries": [{"title": e.title, "text": e.text, "label": e.label, "theorems": [
            {"key": s.key, "source": s.source, "proof": s.proof, "hol": s.hol,
             "uses": list(s.uses), **st(s.statement)} for s in e.theorems]} for e in entries],
        "meanings": {m.key: {"symbol": m.symbol, "kind": m.kind, "says": m.says, "note": m.note,
                             "by": list(m.by), "link": m.link and
                             {"title": m.link.title, "url": m.link.url, "words": m.link.words},
                             "uses": list(m.uses), "step": step,
                             "lines": [st(line) for line in m.lines]} for m, step in used.items()}}


def page(entries: Sequence[Entry], reader: Reader, title: str, about: str = "") -> str:
    """One HTML file. It loads KaTeX, which sets the formulas, from cdnjs.cloudflare.com."""
    template = (Path(__file__).parent / "page.html").read_text(encoding="utf-8")
    # "</" would end the script that holds the data
    content = json.dumps(data(entries, reader), ensure_ascii=False).replace("</", "<\\/")
    for name, value in (("TITLE", html.escape(title)), ("ABOUT", html.escape(about)),
                        ("DATA", content)):
        template = template.replace(f"@@{name}@@", value)
    return template
