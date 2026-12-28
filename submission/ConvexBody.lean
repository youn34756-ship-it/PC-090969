import SimpleRim

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


variable {z : Point}

theorem bodyClosed (c : Curve) : IsClosed (body c) := by
  rw [show body c=⋂ t∈Twice, {z | pairing (c.X t) (c.Y t) (c.z t) z≤0} by
    ext; simp [body]]
  exact isClosed_biInter fun _ _ => isClosed_le (by unfold pairing;fun_prop) continuous_const

theorem pairAffine (A B : ℝ) (o p q : Point) {x y : ℝ} (e : x+y=1) :
    pairing A B o (x • p+y • q) = x*pairing A B o p+y*pairing A B o q := by
  simp only [pairing,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (A*o.1+B*o.2)*e

theorem bodyConvex (c : Curve) : Convex ℝ (body c) := by
  intro p i q j x y a b e t h
  rw [pairAffine _ _ _ _ _ e]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos a (i t h))
    (mul_nonpos_of_nonneg_of_nonpos b (j t h))

theorem bodyBound (i : z∈body c) (v : ∀ t, 0<g t) (j : t∈Twice) :
    envelope c g z≤ -g t*pairing (c.X t) (c.Y t) (c.z t) z := by
  apply (fromEnvelope _ _ _ j).trans
  exact max_le (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (v _).le) (i _ j)) le_rfl

theorem capConcave (c : Curve) (v : ∀ t, 0<g t) : ConcaveOn ℝ (body c) (envelope c g) := by
  refine ⟨bodyConvex c,?_⟩
  intro p i q j x y a b e
  apply toEnvelope
  intro t h
  apply le_max_of_le_right
  rw [pairAffine _ _ _ _ _ e,smul_eq_mul,smul_eq_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (bodyBound i v h) a)
    (mul_le_mul_of_nonneg_left (bodyBound j v h) b)).trans
  exact le_of_eq (by ring)

theorem RimConvergence.positiveIff (l : RimConvergence R φ c) :
    0<envelope c c.g z ↔ strictlyInside c z := by
  refine ⟨fun h => envStrict h (fun t _ => c.gpos t),fun h => ?_⟩
  obtain ⟨t,j,e⟩ := l.attain l.gCont z
  rw [e]
  exact lt_max_of_lt_right (mul_pos_of_neg_of_neg (neg_neg_of_pos (c.gpos t)) (h t j))

theorem RimConvergence.zeroRim (l : RimConvergence R φ c) (h : z∈body c)
    (e : envelope c c.g z=0) : ∃ r∈Ico (0:ℝ) (1/2), c.z r=z := by
  have u : ¬strictlyInside c z := fun w => (l.positiveIff.mpr w).ne' e
  unfold strictlyInside at u
  push Not at u
  obtain ⟨s,i,k⟩ := u
  obtain ⟨t,j,r⟩ := l.covers h i (le_antisymm (h s i) k)
  obtain ⟨a,m,_,_,b⟩ := l.reduce j
  rcases m.2.eq_or_lt with x|x
  · have d : c.z (1/2)=c.z 0 := by simpa using l.closed (t:=0) (left_mem_Icc.mpr (by norm_num))
    rw [x,d] at b
    exact ⟨0,⟨le_rfl,by norm_num⟩,b.symm.trans r⟩
  exact ⟨a,⟨m.1,x⟩,b.symm.trans r⟩

theorem RimConvergence.inPlate (l : RimConvergence R φ c) : body c⊆plate := by
  intro z h
  rcases (envPos c c.g z).eq_or_lt with e|e
  · obtain ⟨r,j,rfl⟩ := l.zeroRim h e.symm
    exact l.inside (oneTurn (Ico_subset_Icc_self j))
  exact l.cap.bound z e

theorem RimConvergence.compactBody (l : RimConvergence R φ c) : IsCompact (body c) :=
  boxCompact.of_isClosed_subset (bodyClosed _) (l.inPlate.trans plateBox)

#print axioms bodyClosed
#print axioms pairAffine
#print axioms bodyConvex
#print axioms bodyBound
#print axioms capConcave
#print axioms RimConvergence.positiveIff
#print axioms RimConvergence.zeroRim
#print axioms RimConvergence.inPlate
#print axioms RimConvergence.compactBody
end Rhombus
