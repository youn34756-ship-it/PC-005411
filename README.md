# PC-5411 · Exact entropy coordinates at fixed scale

[Proof](submission/Proof.md) · [Lean and Python run](check_output.txt) · [Work log](log.md) · [Redacted technical events](trace/tools.jsonl)

**Full solution candidate in the form of an infinite characterization.** The [problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5411) asks which points in a three-dimensional cross-section come from one finite distribution in bits. The answer given here is a countable union of intersections of explicit rational polynomial inequalities in the three coordinates. Each polynomial has a finite evaluation procedure. The whole test has unbounded integer quantifiers and can be expensive even at a single level.

The proof encodes the tight constraints by partial matchings on a rectangle. A factorial substitution integrates a high power of a polynomial over two simplices. Near a witness a neighborhood contributes a polynomial amount. With fixed alphabet size, nonmembership instead gives exponential decay. Fixing the size before increasing the precision keeps exact realization distinct from approximation.

Two geometric consequences provide checks independent of polynomial expansion.

* Every exact point has joint output entropy above 37/50 bits. This rules out a positive-length part of a segment of almost-entropic vectors.
* The entire boundary segment with joint output entropy one is attained by explicit independent components.

## Reproduction

Use Lean 4.35.0, the pinned Mathlib revision and standard Python 3.

```sh
lake build
python -I submission/check.py
```

The recorded run compiles the modules separately in a clean directory with the pinned Mathlib cache. The script checks all strict numerical bounds by interval arithmetic over rational numbers. The function `evaluate(m,s,x,y,z)` returns the number of diagrams and the scaled polynomial value for rational inputs. The example on an excluded endpoint passes the first level, illustrating why one level cannot certify membership.

| Lean module | Verification scope |
|---|---|
| [Entropy](submission/Entropy.lean) | Uniform error for the truncated natural entropy of one atom, including zero |
| [Kernel](submission/Kernel.lean) | Squared discrepancy, perturbation and power bounds |
| [Separation](submission/Separation.lean) | Fixed-size equivalence from the mass and gap estimates, with the polynomial versus exponential limit |
| [Geometry](submission/Geometry.lean) | Scalar inequalities for the excluded region and entropy allocations for the attained segment |

The diagram correspondence, moments, measure estimates, compactness, information identities, concavity and majorization remain written steps. This is a partial Lean formalization.

The question comes from [Matúš and Csirmaz, Entropy region and convolution](https://arxiv.org/abs/1310.5957). Tools used include OpenAI Codex (GPT-6), GitHub CLI, Python, Lean and Mathlib.
