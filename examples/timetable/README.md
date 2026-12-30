# How often can the trains run?

A small complete example of what holpy is for: another program finds an answer, and holpy checks
it. The solver can be fast, complicated or wrong. Only answers that are right get through.

## The problem

A network of train lines repeats every `T` minutes. A train may leave only after the trains it
waits for have arrived. What is the smallest `T` for which a timetable exists?

`network.json` has three invented lines between Rotterdam, The Hague and Utrecht. Each connection
says how long the next departure has to wait, and how many trains are under way on that stretch:

```json
{"from": "line 2 leaves Rotterdam", "to": "line 2 leaves Utrecht", "time": 43, "trains": 1}
```

On its own, line 1 could run every 27.75 minutes, line 2 every 28.67 and line 3 every 27.83. The
transfers between the lines make the answer larger.

The same question comes up for production lines and for circuits. It is known as the maximum cycle
ratio, or the maximum cycle mean when every connection has one train, and it is the eigenvalue of
a matrix in max-plus algebra.

## Run it

From this directory, with holpy installed:

```bash
python solve.py network.json certificate.json
python check.py network.json certificate.json
```

The solver prints

```text
smallest period: 231/8 (about 28.88)
it is set by this closed route:
  line 1 leaves The Hague -> line 2 leaves Rotterdam: 29, 1 train(s)
  line 2 leaves Rotterdam -> line 3 leaves Utrecht: 44, 1 train(s)
  line 3 leaves Utrecht -> line 1 leaves The Hague: 85/2, 2 train(s)
```

and the check ends with `ACCEPTED`. Now change a number in `certificate.json`, for instance the
period to `"29"`, and check again. The answer is `REJECTED`, with the calculation that fails.

## Give the result to somebody without holpy

`check.py` can write the whole proof to a file, with every theorem that it uses:

```bash
python check.py network.json certificate.json --package proof.txt
```

The receiver needs Python 3.10 or later, a file with their **own** network, and one file with tools:

```bash
python -I timetable-receiver.pyz my-network.json proof.txt --accept hol_light
```

The tools have to come from a holpy release, not from the sender. (No release has them yet. Until then,
make them from the source with `python make_receiver.py timetable-receiver.pyz`; the same sources give
the same file.) What the sender gives is only data.

A valid proof is not enough. Take one event with two loops, one train on each, and times 3 and 1, or 3
and 2. Both networks have a valid proof, and `check.py` prints exactly the same for both, because the
times are in the definition of `this_time`. So the receiver's tools make the statement and the tables again from
`my-network.json`, and answer `VERIFIED` only if

- the separate checker accepts every step;
- the proof gives the tables, and every other word that the statement depends on, the same meaning as the receiver's side;
- it takes nothing without proof except the axioms of holpy, which are printed, and imports that the receiver
  accepts. Statements are compared, not their names. `--accept hol_light` accepts all that this
  release takes from HOL Light; `--accept real_add_comm` accepts one;
- its conclusion is the statement about the receiver's network.

The connections must be in the same order in both files. The same network in another order is refused.

## Why the certificate is enough

The certificate has two parts, and each is easy to check:

- **Departure times** that keep every connection at period `T`. So `T` is possible.
- **A closed route** whose total time is exactly `T` times its number of trains. Every timetable
  has to fit this route, so no smaller period is possible.

`theory.py` proves this once, for every network (`certificate_is_enough`). For one network,
`check.py` writes a short proof file in which only arithmetic is left. Use `--keep proof.py` to
save and read it.

## What you have to trust

- The holpy kernel, which checks every step. No step uses Z3 or another oracle.
- The basic laws of the real numbers. holpy takes these from HOL Light, and the check lists them.
- The definitions of `timetable` and `smallest_period` in `theory.py`: is this the question you
  meant?
- That `check.py` copies the network correctly. The saved proof file shows the numbers it used.

You do not have to trust `solve.py` or the certificate.

A receiver trusts less: not holpy, `check.py` or the sender, but Python, the tools (the checker, `network.py`,
`receive.py` and the definitions in `reference.txt`), and the statements that the answer lists.

## Limits

The check takes one to two seconds per connection (measured with 10, 20 and 40 connections), so
this version suits small networks. Numbers are exact: `28.5` is read as 57/2.

| file | what it is |
|---|---|
| `network.json` | the example network |
| `network.py` | reads a network |
| `solve.py` | finds the answer and the certificate, without holpy |
| `theory.py` | the definitions and the general proof |
| `check.py` | checks a certificate with holpy |
| `receive.py` | checks a proof about your own network, without holpy |
| `make_receiver.py` | packs that, the separate checker and the definitions into one file |
| `receive_test.py` | tests, with valid proofs that must not count |
| `timetable_test.py` | tests, with wrong certificates that must be rejected |
