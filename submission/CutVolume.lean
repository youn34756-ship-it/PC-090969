import CutArea

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

structure PlateFunction (u : Point → ℝ) : Prop where
  cont : Continuous u
  pos : ∀ z, 0≤u z
  bound : ∀ z, 0<u z → z∈plate

def mass (u : Point → ℝ) := ∫ z, u z

variable {x h d : ℝ} {X Y g : ℝ → ℝ} {o : Point} {u w : Point → ℝ}

theorem PlateFunction.int (f : PlateFunction u) : Integrable u := by
  apply f.cont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact boxCompact
  intro z e
  exact plateBox (f.bound z (lt_of_le_of_ne (f.pos z) (Ne.symm e)))

theorem PlateFunction.clip (f : PlateFunction u) (a : Continuous w) :
    PlateFunction (clipped u w) :=
  ⟨f.cont.min (continuous_const.max a),fun z => le_min (f.pos z) (le_max_left _ _),
    fun z p => f.bound z (p.trans_le (min_le_left _ _))⟩

theorem PlateFunction.compare (f : PlateFunction u) (a : Continuous w)
    {B e : ℝ} (p : 0<B) (v : ∀ z, 0<u z → B*(u z-w z) ≤ e) :
    B*(mass u-mass (clipped u w)) ≤ volume.real (affected u w)*e := by
  let E := affected u w
  let F := fun z => B*(u z-clipped u w z)
  have i : Integrable F := (f.int.sub (f.clip a).int).const_mul B
  have t : ∀ z ∉ E, F z=0 := by
    intro z m
    have q : max 0 (w z) ≥ u z := not_lt.mp m
    simp [F,clipped,min_eq_left q]
  have l : (∫ z in E, F z) ≤ ∫ _ in E, e := by
    apply setIntegral_mono_on i.integrableOn
      (integrableOn_const (plateFinite (affectedPlate f.bound w))) (affectedMeas f.cont a)
    intro z j
    unfold F clipped
    have m : max 0 (w z)<u z := j
    rw [min_eq_right m.le]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right _ _) _) p.le).trans
      (v z (inAffected j).1)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero t,setIntegral_const,smul_eq_mul] at l
  unfold F at l
  rw [integral_const_mul,integral_sub f.int (f.clip a).int] at l
  exact l

theorem SupportedArc.volumeLoss (r : SupportedArc x h d X Y g o u) (f : PlateFunction u) :
    arcMean (reciprocal g) x h*
      (mass u-mass (clipped u (chordPlane x h X Y g o))) ≤
    512*(d*h)^2*devSize x h X Y g := by
  apply (f.compare (chordCont _ _ _ _ _ _) r.bp (fun _ v => r.lossPoint v)).trans
  have l := r.offsetMean o r.speed.le (r.offsetInt o r.speed.le)
  have a : 0<d*h := mul_pos r.speed r.pos
  exact (mul_le_mul_of_nonneg_left l measureReal_nonneg).trans
    ((mul_le_mul_of_nonneg_right (r.area f.cont f.bound)
      (mul_nonneg (by positivity) r.sizePos)).trans (le_of_eq (by ring)))

#print axioms PlateFunction.int
#print axioms PlateFunction.clip
#print axioms PlateFunction.compare
#print axioms SupportedArc.volumeLoss
end Rhombus
