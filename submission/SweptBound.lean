import ArcCross

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {x h d : ℝ} {X Y g : ℝ → ℝ}

theorem ArcFrame.sweep (r : ArcFrame x h X Y g) (o : Point) (u : 0≤d)
    {t : ℝ} (j : t ∈ arc x h) (p : 0<g t) :
    |offset x d X Y o t| ≤ d*(h*variationAt x h X Y g t+
      rel x h g t*(h*devSize x h X Y g)) := by
  have z : Ioc x t ⊆ arc x h := Ioc_subset_Ioc le_rfl j.2
  rw [r.offsetFormula o d j,abs_mul,abs_of_nonneg u]
  apply mul_le_mul_of_nonneg_left _ u
  have a := ((r.yi.const_mul (X t)))
  have b : IntegrableOn (fun s => |Y t*X s-X t*Y s|) (arc x h) :=
    ((r.xi.const_mul _).sub a).abs
  apply abs_integral_le_integral_abs.trans
  apply (setIntegral_mono_set b (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall z)).trans
  let q := variationAt x h X Y g
  have w : IntegrableOn q (arc x h) := r.centered.sizeInt
  have e : (∫ s in arc x h, |Y t*X s-X t*Y s|) ≤
      ∫ s in arc x h, q t+rel x h g t*q s := by
    apply integral_mono_ae b ((constArcInt _ _ _).add (w.const_mul _))
    exact r.unit.mono fun s l => r.crossBound s t p l
  rw [integral_add (constArcInt _ _ _) (w.const_mul _),arcConst r.pos,integral_const_mul,
    arcIntegral r.pos q] at e
  exact e

theorem ArcFrame.offsetMean (r : ArcFrame x h X Y g) (o : Point) (u : 0≤d)
    (i : IntegrableOn (offset x d X Y o) (arc x h)) :
    arcMean (offset x d X Y o) x h ≤ 2*(d*h)*devSize x h X Y g := by
  let q := variationAt x h X Y g
  let k := h*devSize x h X Y g
  have w : IntegrableOn q (arc x h) := r.centered.sizeInt
  have t := r.relMean.1.mul_const k
  have e : (∫ s in arc x h, offset x d X Y o s) ≤
      ∫ s in arc x h, d*(h*q s+rel x h g s*k) := by
    apply integral_mono_ae i (((w.const_mul h).add t).const_mul d)
    filter_upwards [r.gp,ae_restrict_mem (show MeasurableSet (arc x h) from measurableSet_Ioc)]
      with s p j
    exact (le_abs_self _).trans (r.sweep o u j p)
  rw [integral_const_mul,integral_add (w.const_mul h) t,integral_const_mul,
    integral_mul_const,r.relMean.2,arcIntegral r.pos q] at e
  rw [arcMean,div_le_iff₀ r.pos]
  apply e.trans
  unfold k devSize q variationAt
  exact le_of_eq (by ring)

#print axioms ArcFrame.sweep
#print axioms ArcFrame.offsetMean
end Rhombus
