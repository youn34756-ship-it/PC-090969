import FiberArea

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}

variable {S : Set Point} {m w q : ℝ}


theorem pairedInt (k : IsCompact S) (m a b : ℝ) :
    IntervalIntegrable (pairedSpan S m) volume a b := by
  have h := (spanIntegral k).1
  have f : IntervalIntegrable (fun x => spanY S (m+x)) volume a b := by
    simpa only [add_sub_cancel_right] using
      (h.intervalIntegrable (a:=a+m) (b:=b+m)).comp_add_left m
  have g : IntervalIntegrable (fun x => spanY S (m-x)) volume a b := by
    simpa only [sub_sub_cancel] using
      (h.intervalIntegrable (a:=m-a) (b:=m-b)).comp_sub_left m
  exact f.add g

theorem pairedArea (k : IsCompact S) (u : 0≤w) (e : Prod.fst '' S=Icc (m-w) (m+w)) :
    (∫ q in (0:ℝ)..w, pairedSpan S m q)=volume.real S := by
  obtain ⟨h,d⟩ := spanIntegral k
  have f : IntervalIntegrable (fun x => spanY S (m+x)) volume 0 w := by
    simpa only [add_sub_cancel_right,sub_self] using
      (h.intervalIntegrable (a:=m) (b:=w+m)).comp_add_left m
  have g : IntervalIntegrable (fun x => spanY S (m-x)) volume 0 w := by
    simpa only [sub_self,sub_sub_cancel] using
      (h.intervalIntegrable (a:=m) (b:=m-w)).comp_sub_left m
  unfold pairedSpan
  rw [intervalIntegral.integral_add f g,intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left,sub_zero,add_zero,add_comm,
    intervalIntegral.integral_add_adjacent_intervals h.intervalIntegrable h.intervalIntegrable,
    intervalIntegral.integral_of_le (by linarith),Measure.restrict_congr_set Ioc_ae_eq_Icc,←d]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x j
  have z : Prod.mk x ⁻¹' S=∅ := eq_empty_of_forall_notMem (fun y i =>
    j (e ▸ (show x∈Prod.fst '' S from ⟨(x,y),i,rfl⟩)))
  simp [spanY,z]

theorem pairedPoints (k : IsCompact S) (e : Prod.fst '' S=Icc (m-w) (m+w))
    (h : q∈Icc 0 w) :
    ∃ a b x y : ℝ, (m+q,a)∈S ∧ (m+q,b)∈S ∧ (m-q,x)∈S ∧ (m-q,y)∈S ∧
      pairedSpan S m q≤a-b+(x-y) := by
  have v : m+q∈Prod.fst '' S := by rw [e];constructor <;> linarith [h.1,h.2]
  have u : m-q∈Prod.fst '' S := by rw [e];constructor <;> linarith [h.1,h.2]
  obtain ⟨a,b,i,j,p⟩ := spanWitness k v
  obtain ⟨x,y,l,n,d⟩ := spanWitness k u
  exact ⟨a,b,x,y,i,j,l,n,add_le_add p d⟩

#print axioms pairedInt
#print axioms pairedArea
#print axioms pairedPoints
end Rhombus
