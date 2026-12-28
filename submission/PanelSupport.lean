import CapVolume

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {v : Cap} {p : Panel} {e : Face} {fs : List Face} {x y z : Point} {f : Plane}


theorem moveWithin {S : Set Point} (j : x∈interior S) {g : ℝ → Point}
    (h : Continuous g) (u : g 0=x) : ∃ t∈Ioo (0:ℝ) 1, g t∈S := by
  have v : ∀ᶠ t in 𝓝 (0:ℝ), g t∈S :=
    h.continuousAt.eventually (mem_interior_iff_mem_nhds.mp (u.symm ▸ j))
  obtain ⟨a,b,d,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp v
  obtain ⟨t,m,k⟩ := exists_between (lt_min d.2 zero_lt_one)
  exact ⟨t,⟨m,(lt_min_iff.mp k).2⟩,w ⟨d.1.trans m,(lt_min_iff.mp k).1⟩⟩

theorem Plane.combine (f : Plane) (a b : ℝ) (h : a+b=1) (x y : Point) :
    f.val (a • x+b • y)=a*f.val x+b*f.val y := by
  simp only [val,proj,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination -f.bias*h

theorem Cap.upper (v : Cap) (h : p∈v.cells) (i : z∈v.base) : v.u z≤p.plane.val z := by
  have k := v.valid p h
  obtain ⟨x,j⟩ := k.polygon.full
  obtain ⟨t,d,m⟩ := moveWithin j (g:=fun t : ℝ => (1-t) • x+t • z) (by fun_prop) (by simp)
  have q := v.concave.2 (k.within (interior_subset j)) i (sub_nonneg.mpr d.2.le)
    d.1.le (sub_add_cancel 1 t)
  rw [k.eq m,k.eq (interior_subset j),Plane.combine _ _ _ (sub_add_cancel 1 t),
    smul_eq_mul,smul_eq_mul] at q
  exact le_of_mul_le_mul_left (le_of_add_le_add_left q) d.1

theorem positiveLength (h : x≠y) : 0<(y.1-x.1)^2+(y.2-x.2)^2 := by
  by_contra! e
  apply h
  apply Prod.ext <;> nlinarith [sq_nonneg (y.1-x.1),sq_nonneg (y.2-x.2)]

theorem Polygon.strictSide (k : Polygon fs) (h : e∈fs) (j : z∈interior (insideFaces fs)) :
    side e.a e.b z<0 := by
  obtain ⟨t,i,m⟩ := moveWithin j (g:=drift z (e.b.2-e.a.2) (e.a.1-e.b.1))
    (by unfold drift;fun_prop) (by simp [drift])
  have q := m e h
  simp only [side,pairing,drift] at q ⊢
  linarith only [q,mul_pos i.1 (positiveLength (k.vertices _ h).1)]

theorem Cap.rimZero (v : Cap) (h : e∈v.rim) : v.u e.a=0 ∧ v.u e.b=0 := by
  obtain ⟨_,a,b⟩ := v.polygon.vertices _ h
  refine ⟨v.zero _ ⟨subset_closure a,fun j => ?_⟩,v.zero _ ⟨subset_closure b,fun j => ?_⟩⟩
  · have d := v.polygon.strictSide h j
    simp [side,pairing] at d
  have d := v.polygon.strictSide h j
  unfold side pairing at d
  linarith only [d]

#print axioms moveWithin
#print axioms Plane.combine
#print axioms Cap.upper
#print axioms positiveLength
#print axioms Polygon.strictSide
#print axioms Cap.rimZero
end Rhombus
