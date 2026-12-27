# Research log · PC-5411

UTC, 26 December 2026. The [technical trace](trace/tools.jsonl) includes selected tool inputs, numerical exploration, the proof draft, Lean development, errors, corrections and check results. Unrelated activity, duplicate output and personal paths are omitted.

- 19:32. Checked the issue list and the source of the question. Reduced the laws to independent half-bit inputs and deterministic output pairs. The missing-coordinate constraints imply injectivity in each row and column. Explored bounds on the entropy lost when multiple cells get the same joint label.
- 19:33. Used the heavy input atoms and conditioning outside their central cell to recover the light-tail entropies. Explored a split by total light mass and a cap on the second largest output. Separately sought a characterization with no unknown real probability parameters via moments of polynomial entropy approximations.
- 19:34. Chose rational thresholds for the exclusion proof. Derived the fixed-alphabet criterion by a shrinking neighborhood lower bound and compactness. Began Lean checks of the constants, kernel and power estimate.
- 19:35. Checked the exponential separation and implemented the factorial rule and rational entropy bounds. Evaluated the first level for a point on the excluded segment. The positive value above threshold is expected at this coarse level.
- 19:36–19:37. Proved the uniform atom truncation estimate in Lean via a telescoping geometric tail. Corrected the syntax of the order comparison. Wrote the characterization, fixed-scale exclusion and boundary realization.
- 19:37–19:38. Started a clean verification, reviewed source attribution, exported technical excerpts, checked the official records index and repeated the all-state issue search.
- 19:39. The clean verification completed with all 25 theorem dependency reports and the exact Python diagnostics.

## 2026-12-27 · Exact characterization via rational boxes

Replaced the main proof by a direct test with explicit crossed bounds on marginal entropies. Proved necessity by flooring the weights and sufficiency by compactness of a fixed cube and passage through each finite inequality. Verified the section coordinates by exhausting its 16 subsets. Rebuilt all seven modules in an empty directory and compared source bytes. All 31 axiom reports use only standard axioms. The rational examples in grid.py and the supplementary checks in check.py passed. The earlier approach is retained separately.
