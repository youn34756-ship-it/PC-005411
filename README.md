# PC-5411 · Which entropy vectors come from a single finite law?

For the [normalized Ingleton section](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5411), exact realization in bits is equivalent to membership in an explicit countable union of intersections of finite unions of rational polyhedra in the three free coordinates. Each level has a finite test. There is no general finite stopping guarantee.

[Proof](submission/Proof.md) · [Lean conclusion](submission/SectionEq.lean) · [Compiler output](check_output.txt) · [Development](log.md) · [Technical excerpts](trace/tools.jsonl)

The proof bounds truncated logarithms on rational boxes. Fixing a finite table before passing to the limit yields one distribution with all 16 entropies exactly as specified. The question comes from [Matúš and Csirmaz](https://arxiv.org/abs/1310.5957).

## Reproduction

Use Lean 4.35.0 with the Mathlib revision pinned in lakefile.toml, and Python 3.

```sh
lake update
lake exe cache get
lake build
python -I submission/grid.py
python -I submission/check.py
```

The clean local run compiled seven modules in dependency order using the pinned dependency cache. The main theorem `Spectrum.pc5411_section` uses Entropy, Boxes, Exact and SectionEq. The finite-level implementation in grid.py is an independent illustration. The other modules and check.py concern the separate [supplement](submission/Supplement.md), which contains additional written arguments outside the main formalization. This expert-reviewed problem has no official checking program.

Developed with OpenAI Codex (GPT-6), Lean, Mathlib, Python and GitHub CLI.
