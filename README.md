# PC-90969 · A single concave cap is strictly suboptimal

For the [clamped rhombus](https://github.com/OpenRSI-Foundation/physics-commons/issues/8669), **K < C** even with arbitrarily many internal folds and perimeter sides. This is a full solution candidate for expert review. The proof gives no quantitative separation.

[Proof](submission/Proof.md) · [Final theorems](submission/RhombusResult.lean) · [Expanded definitions](statement.txt) · [Sequential build](check_output.txt) · [Lake build](lake_output.txt) · [Research log](log.md) · [Redacted tool history](trace/tools.jsonl)

## Proof guide

1. The total fold cost is twice the rim cost. A closed chain supremum M bounds all cap ratios below by 10/M. A rational pyramid has quotient 1260500/20111 < 63.
2. A chord replacement localizes lost volume and controls oscillation even when the number of sides grows. Compactness and inscribed meshes yield an extremal envelope of volume M and unit rim cost.
3. A second-difference comparison and convolution give KM ≤ 10. Under equality, two localized symmetric averages lose only second order in the objective. Cancellation between opposite Hessian signs bounds the inward curvature integral. A finite shift then forces constant slope.
4. The resulting distance profile has quotient above 63 by paired sections of inner parallel sets. This contradicts the test pyramid. The bound 63 applies only to the distance comparison.

The theorem `Rhombus.pc90969_expanded` displays both infima. Smooth fields can change sign. A polygonal partition is encoded by convex cells with split edges and opposite incidence on every internal edge. Section 1 of the proof explains the subdivision convention. The Lean input is this geometric representation. There is no conversion program for arbitrary mesh file formats.

## Reproduction

Use Lean 4.35.0 with the included Lake manifest and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. With the toolchain and dependencies available, run in a fresh checkout with Python 3.

```sh
lake build > rebuild.log 2>&1
lake env lean Inspect.lean
python3 -I audit.py rebuild.log
python3 -I audit.py
python3 -I submission/check.py
```

The problem is V6 with no official checking program. Both saved logs are local evidence from clean project builds using the pinned dependency cache. The first uses sequential Lean invocations in dependency order. The second uses Lake and includes 42 suggestions about adopting the Lean module system for Mathlib imports. The audit checks every one of 872 theorem names across 212 source files against each log and accepts only subsets of `propext`, `Classical.choice` and `Quot.sound`. It permits only those module-style suggestions as warnings. The independent Python check uses exact fractions for the polygon and scalar inequalities.

## Sources and tools

Xinglang Zhang and Zhiqing Cui's [supporting note](https://github.com/DelicateNorman/rhombic-slab/blob/f01a10834b203a0a8e9fcbb2b4f036071a89d145/proof.md) gives the starting cap work, scaling and chord constructions. Their [example](https://github.com/DelicateNorman/rhombic-slab/blob/f01a10834b203a0a8e9fcbb2b4f036071a89d145/roof.json) was examined in exploration. [Yohtaro Soga's result](https://github.com/OpenRSI-Foundation/physics-commons/issues/9609) treats a fixed bound on the number of sides. No result from that submission is used.

Tools included OpenAI Codex (GPT-6), GitHub CLI, Python, NumPy, SciPy, Lean and Mathlib. The trace contains selected technical calls and results from development, including superseded attempts. Use the current sources and build logs for verification.
