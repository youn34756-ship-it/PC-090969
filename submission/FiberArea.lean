import MeanBudget

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}

variable {S : Set Point} {m w q : ℝ}


def spanY (S : Set Point) (x : ℝ) := volume.real (Prod.mk x ⁻¹' S)
def pairedSpan (S : Set Point) (m q : ℝ) := spanY S (m+q)+spanY S (m-q)

theorem spanIntegral (k : IsCompact S) :
    Integrable (spanY S) ∧ (∫ x, spanY S x)=volume.real S := by
  have a : Integrable (S.indicator (1 : Point → ℝ)) (volume.prod volume) :=
    (integrable_indicator_iff k.measurableSet).mpr
      (integrableOn_const k.measure_lt_top.ne)
  have h : (fun x => ∫ y, S.indicator (1 : Point → ℝ) (x,y)) = spanY S := by
    funext x
    have v : (fun y => S.indicator (1 : Point → ℝ) (x,y)) =
        (Prod.mk x ⁻¹' S).indicator 1 := by
      funext y
      classical
      by_cases h : (x,y)∈S
      · rw [indicator_of_mem h,indicator_of_mem (show y∈Prod.mk x ⁻¹' S from h)];rfl
      rw [indicator_of_notMem h,indicator_of_notMem (show y∉Prod.mk x ⁻¹' S from h)]
    rw [v,integral_indicator_one (k.measurableSet.preimage
      (show Measurable (Prod.mk x) by fun_prop))]
    rfl
  rw [←h]
  exact ⟨a.integral_prod_left,(integral_prod _ a).symm.trans
    (integral_indicator_one k.measurableSet)⟩

theorem compactFiber (k : IsCompact S) (x : ℝ) : IsCompact (Prod.mk x ⁻¹' S) := by
  refine (k.image continuous_snd).of_isClosed_subset
    (k.isClosed.preimage (show Continuous (Prod.mk x) by fun_prop)) ?_
  exact fun y j => ⟨(x,y),j,rfl⟩

theorem spanWitness (k : IsCompact S) (h : x∈Prod.fst '' S) :
    ∃ y z : ℝ, (x,y)∈S ∧ (x,z)∈S ∧ spanY S x≤y-z := by
  obtain ⟨⟨v,w⟩,i,rfl⟩ := h
  have j : (Prod.mk v ⁻¹' S).Nonempty := ⟨w,i⟩
  obtain ⟨a,u⟩ := (compactFiber k v).exists_isLeast j
  obtain ⟨b,d⟩ := (compactFiber k v).exists_isGreatest j
  refine ⟨b,a,d.1,u.1,?_⟩
  have e : (Prod.mk v ⁻¹' S)⊆Icc a b := fun _ h => ⟨u.2 h,d.2 h⟩
  apply (measureReal_mono e (by simp)).trans
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr (u.2 d.1))]

theorem centeredSpan (k : IsCompact S) (h : S.Nonempty) (v : Convex ℝ S) :
    ∃ m w : ℝ, 0≤w ∧ Prod.fst '' S=Icc (m-w) (m+w) := by
  have u := k.image continuous_fst
  obtain ⟨a,i⟩ := u.exists_isLeast (h.image _)
  obtain ⟨b,j⟩ := u.exists_isGreatest (h.image _)
  have e := (v.linear_image (LinearMap.fst ℝ ℝ ℝ)).ordConnected
  have d := i.2 j.1
  refine ⟨(a+b)/2,(b-a)/2,by linarith,?_⟩
  rw [show (a+b)/2-(b-a)/2=a by ring,show (a+b)/2+(b-a)/2=b by ring]
  exact Subset.antisymm (fun _ p => ⟨i.2 p,j.2 p⟩) (e.out i.1 j.1)

#print axioms spanIntegral
#print axioms compactFiber
#print axioms spanWitness
#print axioms centeredSpan
end Rhombus
