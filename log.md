# Research log · PC-90969

UTC, 26 December 2026. Technical excerpts in trace/tools.jsonl include searches, tests, proof drafts, Lean sources and outputs. Private data, unrelated work, redundant commands and repeated output are omitted.

- 19:10. Refreshed the official collection and contributions. Checked the issue and its comments. Read the fixed supporting note, including the upper and lower certificates, centering and boundary coarsening. Examined the normal directions and nonconstant slope magnitudes of the example cap.
- 19:11. Investigated what equality would imply for the boundary gradient and interior Hessian. Adapted the chord argument to a single short arc. A strip estimate restricts the part affected by the cut and yields a bound on the oscillations of the slope and normal. Used compactly supported translations to test equality at a free arc.
- 19:12. Checked whether constant slopes could be excluded using perturbations of a flat face. A side shares a single supporting line, so arbitrary variations along it need not give independent first variations. Changed to an area comparison for inner parallel bodies. Tested rounded footprints and rational polygonal pyramids, finding a short exact separation at 63.
- 19:13–19:15. Verified rational and cubic inequalities in Lean. Wrote out the limiting cap and the measure comparison. Used tangential differentiation in a normal collar to convert a small normal mass into constancy of the boundary trace. Rechecked the issue list.
- 19:16. Verified the matrix cancellation, normal error, logarithmic variance and limiting scalar estimates in Lean. Independently computed the polygon work and area with exact fractions.
- 19:17–19:18. Started a serial rebuild against the pinned Mathlib revision in a clean directory, reviewed the proof dependencies, checked the issue list and assembled the technical excerpts.
- 19:18. The clean run passed with 27 axiom reports. The rational verification returned the claimed quotient. Compared the replay sources with the submission files byte for byte.
