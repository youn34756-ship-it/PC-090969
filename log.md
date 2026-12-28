# Research log · PC-90969

UTC, 26 December 2026. Technical excerpts in trace/tools.jsonl include searches, tests, proof drafts, Lean sources and outputs. Private data, unrelated work, redundant commands and repeated output are omitted.

- 19:10. Refreshed the official collection and contributions. Checked the issue and its comments. Read the fixed supporting note, including the upper and lower certificates, centering and boundary coarsening. Examined the normal directions and nonconstant slope magnitudes of the example cap.
- 19:11. Investigated what equality would imply for the boundary gradient and interior Hessian. Adapted the chord argument to a single short arc. A strip estimate restricts the part affected by the cut and yields a bound on the oscillations of the slope and normal. Used compactly supported translations to test equality at a free arc.
- 19:12. Checked whether constant slopes could be excluded using perturbations of a flat face. A side shares a single supporting line, so arbitrary variations along it need not give independent first variations. Changed to an area comparison for inner parallel bodies. Tested rounded footprints and rational polygonal pyramids, finding a short exact separation at 63.
- 19:13–19:15. Verified rational and cubic inequalities in Lean. Wrote out the limiting cap and the measure comparison. Used tangential differentiation in a normal collar to convert a small normal mass into constancy of the boundary trace. Rechecked the issue list.
- 19:16. Verified the matrix cancellation, normal error, logarithmic variance and limiting scalar estimates in Lean. Independently computed the polygon work and area with exact fractions.
- 19:17–19:18. Started a serial rebuild against the pinned Mathlib revision in a clean directory, reviewed the proof dependencies, checked the issue list and assembled the technical excerpts.
- 19:18. The clean run passed with 27 axiom reports. The rational verification returned the claimed quotient. Compared the replay sources with the submission files byte for byte.

## 28 December 2026 UTC

- 04:05–04:20. Derived the oscillation bounds for log slopes and normals, grid compactness and Lipschitz representatives via shrinking interval averages. Rebuilt 19 files with 46 reports.
- 04:21–05:04. Localized chord volume loss, compared inscribed meshes, proved contact, coverage, inward collar and finite shift estimates. A clean build reached 95 files and 330 reports.
- 05:06–05:49. Formalized the smooth and polygonal classes, flux identity, extraction of efficient chains, pyramid, distance comparison and weak Hessian bound. The 165-file build gave 641 reports. Global smoothing alone left a first-order error.
- 05:51–06:21. Replaced the measure argument in the first manuscript by a fine smooth kernel followed by two localized segment averages. Proved an explicit positive splitting, the integrated trace bound, a square mean inequality and the tube estimate by double counting. Secant comparison gives cubic loss and closes the contradiction.
- 06:21–06:29. Rebuilt the entire project twice in fresh directories. Checked the theorem signatures, matching source files, axiom reports and rational arithmetic. The sequential run had no warnings. The Lake run reported 42 module import style suggestions. Reviewed the proposal and the fixed-side result against the current problem listing. Updated the manuscript to follow the formal proof.

Earlier log entries and trajectory excerpts describe intermediate versions. The two previous standalone files Cut and Collar are superseded by the full chain of modules. The current comparison uses paired sections and avoids a mixed-area theorem.
