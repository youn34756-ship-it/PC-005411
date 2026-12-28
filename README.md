# PC-5411 · Which points of the normalized Ingleton section are entropic?

The realized set is a countable union of analytic images of open rational cubes. A second description uses only the three input coordinates and discrete choices. On each analytic piece a fixed finite grid realizes the entire piece with analytic weights.

Two explicit three-dimensional boxes in the section illustrate the distinction. Every point in one has a realization on at most 16384 rows. No point in the other is realized by any single finite law. The separating condition is strict, **h(kl) > 93/125** for every realized point. At h(kl) = 1 the whole allowed segment is realized on 64 rows.

[Proof and exact boxes](submission/Proof.md) · [Combined Lean theorem](submission/PC5411.lean) · [New exclusion box](submission/MissingVolume.lean) · [Additional realization region](submission/AdditionalRegion.lean)

## What changed after review

This revision replaces the general approximation test in the [original version](https://github.com/youn34756-ship-it/PC-005411/tree/ca2d0c19af5bc10ab54aa5e99390430566255fcd). It starts from two independent half-bit inputs and output colorings that allow recovery along every active row and column. The proof eliminates free real probability parameters by analytic selection, including multiple roots, while retaining all entropy equations. Direct region tests apply before any search over expressions.

The claim is an exact set characterization. Expressions may involve limits, rational cuts and exact real equality. No uniform alphabet bound, effective enumeration of certified charts or terminating general membership algorithm is claimed.

| Question | Lean entry point |
|---|---|
| How does the theorem match the original finite alphabets, units and closure? | [sameLaws and sameBody](submission/OriginalSection.lean) |
| Why do the discrete choices suffice? | [eliminate](submission/Eliminate.lean) and [pc5411_discrete](submission/DiscreteSection.lean) |
| How are analytic images certified and shown to cover the set? | [pc5411_charts](submission/AnalyticAtlas.lean) |
| Which points might lie on no realized analytic arc? | [exceptionalCountable](submission/PatchLaws.lean) |
| How do the direct bounds and constructions work? | [Detailed arguments, §§3–5](submission/Segments.md), [excludedBand](submission/ForbiddenRegion.lean), [fullTopSegment and missingSegment](submission/MissingSegment.lean) |

## Reproduction

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The other revisions are fixed in the Lake manifest. In a fresh checkout run

```sh
lake exe cache get
lake build
python3 -I submission/check.py
python3 -I audit_generator.py
python3 -I verify.py
```

The Python scripts check integer bounds and numerical examples, exercise the segment formulas on 700 input grids and compare the archived build logs with the source list and theorem names. They are independent of the Lean proofs. The replay scripts are optional helpers for the Linux dependency cache used during development. The [problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5411) is reviewed by experts and has no official checking program.

[Direct Lean build](check_output.txt) · [Lake build](lake_output.txt) · [Cross-checks](checks.txt) · [Work log](log.md) · [First revision log](prior-log.md) · [Redacted technical excerpts](trace/)

Based on the question of [Matúš and Csirmaz](https://arxiv.org/abs/1310.5957), using the fixed bit units of PC-5411. See [Studený, Lemma 8](https://arxiv.org/abs/2012.04092) for the double Markov principle used in the supplementary equality argument. Developed with OpenAI Codex (GPT-6), Lean, Mathlib and Python.
