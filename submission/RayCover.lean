import RayChart

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}

def gapAt (c : Curve) (v : Point) (h : ℝ) (x : Point) :=
  max 0 (envelope c c.g (x+h • v)+envelope c c.g (x+(-h) • v)-2*envelope c c.g x)

theorem gapFlip (c : Curve) (v : Point) (h : ℝ) (x : Point) :
    gapAt c (-v) h x=gapAt c v h x := by
  simp [gapAt,add_comm]

theorem RimConvergence.bodyOfPos (l : RimConvergence R φ c) (i : 0<envelope c c.g x) :
    x∈body c := fun _ j => (l.positiveIff.mp i _ j).le

theorem RimConvergence.rayCover (l : RimConvergence R φ c) (a : 0≤h)
    (i : 0<envelope c c.g (x+(-h) • v)) (j : envelope c c.g (x+h • v)=0) :
    x ∈ ray c v '' window c v h := by
  let f := fun t : ℝ => x+t • v
  have k : Continuous f := by unfold f;fun_prop
  have b : -h≤h := by linarith
  obtain ⟨t,m,n,e⟩ := isPreconnected_closed_iff.mp (isPreconnected_Icc (a:=-h) (b:=h))
    (f ⁻¹' body c) {t|envelope c c.g (f t)=0} ((bodyClosed _).preimage k)
    (isClosed_eq (l.cap.cont.comp k) continuous_const)
    (fun t _ => (envPos c c.g (f t)).eq_or_lt.elim (fun r => Or.inr r.symm)
      (fun r => Or.inl (l.bodyOfPos r))) ⟨-h,left_mem_Icc.mpr b,l.bodyOfPos i⟩
      ⟨h,right_mem_Icc.mpr b,j⟩
  obtain ⟨s,o,r⟩ := l.zeroRim (z:=f t) n e
  have u := l.positiveIff.mp i s (oneTurn (Ico_subset_Icc_self o))
  have d := rayBase c v s 0
  simp only [zero_smul,add_zero,zero_mul] at d
  change c.z s=x+t • v at r
  conv_lhs at d => arg 4; rw [r]
  rw [rayOffset] at d u
  have p : 0<dotN c v s := by
    by_contra! q
    linarith only [u,d,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr m.1) q]
  refine ⟨(s,-t),⟨⟨o,p⟩,neg_le_neg m.2,neg_le.mp m.1⟩,?_⟩
  simp [ray,r,neg_smul]

theorem RimConvergence.gapCover (l : RimConvergence R φ c) (a : 0≤h)
    (i : 0<gapAt c v h x) :
    x∈ray c v '' window c v h ∪ ray c (-v) '' window c (-v) h := by
  have d := (lt_max_iff.mp i).resolve_left (lt_irrefl _)
  rcases (envPos c c.g (x+h • v)).eq_or_lt with b|b
  · exact Or.inl (l.rayCover a (by linarith [envPos c c.g x]) b.symm)
  rcases (envPos c c.g (x+(-h) • v)).eq_or_lt with m|m
  · exact Or.inr (l.rayCover a (by simpa using b) (by simpa using m.symm))
  have e := (capConcave c c.gpos).2 (l.bodyOfPos b) (l.bodyOfPos m)
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  rw [show (1/2:ℝ) • (x+h • v)+(1/2:ℝ) • (x+(-h) • v)=x by module,
    smul_eq_mul,smul_eq_mul] at e
  linarith

#print axioms gapFlip
#print axioms RimConvergence.bodyOfPos
#print axioms RimConvergence.rayCover
#print axioms RimConvergence.gapCover
end Rhombus
