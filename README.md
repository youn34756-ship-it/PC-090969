# PC-90969 · One concave cap is strictly suboptimal on the clamped rhombus

**Full solution candidate for expert review.** In the notation of [the question](https://github.com/OpenRSI-Foundation/physics-commons/issues/8669), K < C. The proof establishes strictness without a quantitative estimate for C − K.

[Self-contained argument](submission/Proof.md) · [Verification output](check_output.txt) · [Work log](log.md) · [Redacted technical events](trace/tools.jsonl)

## How to check the argument

1. A rational comparison pyramid has quotient 1260500/20111 < 63.
2. The chord estimate in §2 localizes volume loss to an area of order the arc length. The estimate implies Lipschitz regularity for the normal and the slope of a limiting optimal cap, even for an unbounded number of sides.
3. Under equality, localized averaging of small translations costs at most second order in the unrestricted problem. The cancellation between the rim and the interior Hessian forces a constant slope along each free boundary arc. Straight portions and continuity then force the distance profile on the entire footprint.
4. The inner parallel sets and the planar mixed-area inequality give a quotient above 63 for every distance profile. The contradiction yields strictness. The number 63 only bounds that restricted class from below.

## Reproduction

Use Lean 4.35.0 and the Mathlib revision pinned in lakefile.toml. The Python comparison uses standard Python 3.

```sh
lake build
python -I submission/check.py
```

The recorded run compiles each module in a clean directory against the pinned Mathlib cache. The Lean modules verify selected steps.

| Module | Content |
| --- | --- |
| [Cut](submission/Cut.lean) | Arc slack, area estimate, cost and absorption |
| [Oscillation](submission/Oscillation.lean) | Logarithmic variance bound and finite averaging identity |
| [Collar](submission/Collar.lean) | Matrix cancellation, normal error, comparison of scales and vanishing mixed derivative limit |
| [Distance](submission/Distance.lean) | Comparison polygon, parallel-area identities, disk and rounded cases |

Compactness, the limiting envelope, the change of variables for the Hessian measure, the collar integrations and convex geometry remain written arguments. No finite mesh optimization is needed.

## Attribution

The normalization and starting cap and chord constructions come from Xinglang Zhang and Zhiqing Cui's [supporting note](https://github.com/DelicateNorman/rhombic-slab/blob/f01a10834b203a0a8e9fcbb2b4f036071a89d145/proof.md). We examined their upper certificate during exploration. The only polygon used in the proof is specified and checked directly in this repository.

Tools used include OpenAI Codex (GPT-6), GitHub CLI, Python, NumPy, SciPy, Lean and Mathlib.
