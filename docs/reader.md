# Reading statements

The kernel checks that a proof proves its statement. It can't check that the statement says what you
mean. `python -m holpy.reader` writes stored statements in LaTeX, with the definitions behind them, so
that a person can check that part:

```bash
python -m holpy.reader ergodic.birkhoff                    # Markdown for GitHub, to the terminal
python -m holpy.reader limits real.sqrt_neg -o read.html   # a web page; a theory means all its theorems
python -m holpy.reader limits -o limits.tex                # a LaTeX document
```

For example, `nat.sub_add` is stored as `y ≤ x ⟶ x - y + y = x` and written as

> Let $`y, x : \mathbb{N}`$.
>
> Assume
>
> 1. $`y \le x`$
>
> Then $`x \mathbin{\dot{-}} y + y = x`$.

The web page has a button for each definition, which opens it in its place, and keeps in your browser what
you marked as read. Its list of definitions goes from simple to complex: the first ones use no other
definition, and each later one uses only those before it. You can mark each as read there, and a result says
how many of the definitions behind it you have read. An entry is unread again
when anything you see of it changes: the statement, a definition behind it, the words, or the notation. The page
loads [KaTeX](https://katex.org) from cdnjs.cloudflare.com.

## What you can rely on

The LaTeX is made from the term that the theory loader reads from the JSON, not from a description or a
comment. What notation usually leaves out is written:

| in the statement | in LaTeX |
|---|---|
| the type of a variable, free or bound | $`n : \mathbb{N}`$ |
| a natural number used as a real | $`{n}_{\mathbb{R}}`$ |
| subtraction of natural numbers, which stops at 0 | $`m \mathbin{\dot{-}} n`$ |
| the type of a number or constant that nothing else fixes | $`{0}_{:\,\mathbb{R}}`$ |
| a function of two arguments | $`d : X \times X \to \mathbb{R}`$ |
| a function of one pair | $`f : (X \times X) \to \mathbb{R}`$ |
| a constant without a notation | its name, $`\operatorname{seq-lim}(u, l)`$ |

Conventions that a formula can't show, such as $`x / 0 = 0`$, are notes in the list of definitions, with the
theorem that proves them. A name without a definition and a statement without a proof are marked.

Two different statements should not look the same. The tests change statements in one place (another
constant, arguments swapped, parentheses moved, an assumption left out, another variable) and compare what is
seen. They only treat as equal: other names of bound variables, `f` and `x ↦ f x`, `Suc n` and
`n + 1`, and the ways to bracket `A ∧ B ∧ C`.

This is a test, not a proof: the reader is not part of the kernel. The LaTeX does not say whether the
assumptions can hold together, or whether a definition is the one you have in mind. `As stored` on the page
shows the statement as holpy prints it. For what a theorem rests on, see [What you trust](trust.md).

## Your own theories

```bash
python -m holpy.reader --path my_theories --list results.json --title "Main results" -o results.html
```

`--path` adds a directory with theories. `--list` is a JSON list of theorems to read together, with what a
person says about them, to compare:

```json
[{"title": "Birkhoff's theorem", "label": "as published", "text": "Averages along an orbit converge.",
  "theorems": ["ergodic.birkhoff"]}]
```

A constant without a notation is written by its name. For another notation, write
`my_theories/meta/notation.json`, or give a file with `--notation`. It has the form of
`holpy/library/meta/notation.json`:

```json
{"types": {"extreal": "\\overline{\\mathbb{R}}"},
 "constants": {"dist": {"tex": "d(#1, #2)"},
               "my_plus": {"tex": "#1 \\oplus #2", "prec": 65, "args": [65, 66],
                           "note": "the maximum", "by": ["my_theory.my_plus_max"]}}}
```

`#1` and `#2` are the arguments, `prec` is the priority of the whole, and `args` the least priority that an
argument needs to go without parentheses. The other fields are those of `Entry` in `holpy/reader/latex.py`.

A concept that no formula names can be words, and `says` explains a symbol or a concept under each statement
that uses it:

```json
{"prefixes": ["my"],
 "constants": {"my_convex": {"tex": "#2 \\text{ is convex on } #1", "prec": 50, "args": [51, 51]},
               "my_ball": {"tex": "B_{#1}(#2)", "prec": 97, "says": "the open ball around $0$"}}}
```

These words are a summary that nothing checks, so the exact definition is always listed with them. Say what
the definition says: a distance that can be $`0`$ between different points is a pseudometric, not a metric.
`prefixes` are left out of names, so `my_open_set` is written $`\operatorname{open-set}`$; list a name under
`whole` if it would then be the same as another one.

`links` name a page of an encyclopedia for a notion, and `here` says how the definition differs from it.
Leave `here` out only if you compared the two; the page then says "the same definition":

```json
{"links": {"my_convex": {"title": "Convex function (Wikipedia)",
                         "url": "https://en.wikipedia.org/wiki/Convex_function",
                         "here": "the set does not have to be convex"}}}
```

Do not give two constants of the same type the same notation. A name in the list of definitions always says
which constant it is.
