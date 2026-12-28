import FoldMesh

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {v : Cap} {p : Panel} {e : Face} {fs : List Face} {x y z : Point} {f : Plane}


theorem facesClosed (fs : List Face) : IsClosed (insideFaces fs) := by
  rw [show insideFaces fs=⋂ e∈{e | e∈fs}, {z | side e.a e.b z≤0} by ext;simp [insideFaces]]
  exact isClosed_biInter (fun _ _ => isClosed_le (by unfold side pairing;fun_prop) continuous_const)

theorem Cap.baseCompact (v : Cap) : IsCompact v.base :=
  boxCompact.of_isClosed_subset (facesClosed _) (v.inside.trans plateBox)

theorem Cap.nonneg (v : Cap) (z : Point) : 0≤v.u z := by
  by_cases j : z∈v.base
  swap
  · exact (v.outside z j).ge
  obtain ⟨x,i,h⟩ := v.baseCompact.exists_isMinOn ⟨z,j⟩ v.cont.continuousOn
  let S := v.base ∩ {p | v.u p=v.u x}
  have k : IsCompact S := v.baseCompact.inter_right (isClosed_eq v.cont continuous_const)
  obtain ⟨y,⟨a,b⟩,d⟩ := k.exists_isMaxOn ⟨x,i,rfl⟩ continuous_fst.continuousOn
  change v.u y=v.u x at b
  by_cases q : y∈interior v.base
  swap
  · have e := v.zero y ⟨subset_closure a,q⟩
    exact (e.symm.trans b).le.trans (h j)
  obtain ⟨ε,w,m⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp q)
  let r : Point := (y.1+ε/2,y.2)
  let s : Point := (y.1-ε/2,y.2)
  have u : r∈v.base := by
    apply m
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [r,sub_self,abs_zero,add_sub_cancel_left,abs_of_pos (half_pos w)]
    exact max_lt (by linarith) w
  have t : s∈v.base := by
    apply m
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    simp only [s,sub_self,abs_zero,sub_right_comm y.1 (ε/2),zero_sub,abs_neg,abs_of_pos (half_pos w)]
    exact max_lt (by linarith) w
  have o := v.concave.2 u t (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  have l : (1/2:ℝ) • r+(1/2:ℝ) • s=y := by
    apply Prod.ext <;> simp only [r,s,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> ring
  rw [l,smul_eq_mul,smul_eq_mul] at o
  have g : v.u r=v.u x := by linarith [show v.u x≤v.u r from h u,show v.u x≤v.u s from h t]
  have n : r.1≤y.1 := d (show r∈S from ⟨u,g⟩)
  exact False.elim ((lt_add_of_pos_right y.1 (half_pos w)).not_ge n)

theorem Cap.admissible (v : Cap) : PlateFunction v.u :=
  ⟨v.cont,v.nonneg,fun z h => v.inside (Classical.byContradiction fun i => h.ne' (v.outside z i))⟩

theorem Cap.massPos (v : Cap) : 0<mass v.u := by
  obtain ⟨z,i⟩ := v.nonzero
  exact integral_pos_of_integrable_nonneg_nonzero v.cont v.admissible.int v.nonneg i

#print axioms facesClosed
#print axioms Cap.baseCompact
#print axioms Cap.nonneg
#print axioms Cap.admissible
#print axioms Cap.massPos
end Rhombus
