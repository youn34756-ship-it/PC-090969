import NormalFoot

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


def tube (c : Curve) (p : Point) := inward c p.1 p.2
def band (ρ : ℝ) := Ico (0:ℝ) (1/2) ×ˢ Ioo 0 ρ
def collar (c : Curve) (ρ : ℝ) := {z | z∈interior (body c) ∧ depth c z<ρ}

theorem RimConvergence.reach (l : RimConvergence R φ c) :
    ∃ ρ>0, ∀ s∈Twice, ∀ r, 0<r → r<ρ →
      inward c s r∈interior (body c) ∧ depth c (inward c s r)=r ∧
      ∀ t∈Twice, squareDist (c.z t) (inward c s r)≤r^2 → c.z t=c.z s := by
  obtain ⟨L,u,w⟩ := l.tangentError
  obtain ⟨δ,v,h⟩ := l.interiorRadius
  refine ⟨min δ (1/(2*L)),by positivity,?_⟩
  intro s i r p q
  obtain ⟨a,b⟩ := lt_min_iff.mp q
  have x := h s i r p a
  have y := interior_subset x
  have z := l.depthLower y i
  rw [l.normalLength i r] at z
  rw [lt_div_iff₀ (by positivity)] at b
  have k (t) (j : t∈Twice) (d : squareDist (c.z t) (inward c s r)≤r^2) :
      c.z t=c.z s := by
    have m : squareDist (c.z t) (inward c s r) =
        squareDist (c.z s) (c.z t)+2*r*pairing (c.X s) (c.Y s) (c.z s) (c.z t)+r^2 := by
      simp only [squareDist,inward,pairing]
      linear_combination r^2*(l.unit _ i)
    rw [m] at d
    by_contra e
    have f := (pow_pos (dist_pos.mpr (Ne.symm e)) 2).trans_le (squareLower _ _)
    linarith only [d,mul_le_mul_of_nonneg_left (w s i t j) p.le,mul_lt_mul_of_pos_right b f]
  refine ⟨x,?_,k⟩
  obtain ⟨t,j,e⟩ := l.normalForm y
  have g := oneTurn (Ico_subset_Icc_self j)
  have f : squareDist (c.z t) (inward c s r)=depth c (inward c s r)^2 := by
    rw [e,l.normalLength g,←e]
  rw [k t g (f.le.trans z),l.normalLength i] at f
  nlinarith [l.depthPos x]

theorem RimConvergence.collarChart (l : RimConvergence R φ c) :
    ∃ ρ>0, ∀ δ, δ≤ρ → BijOn (tube c) (band δ) (collar c δ) := by
  obtain ⟨ρ,p,h⟩ := l.reach
  refine ⟨ρ,p,?_⟩
  intro δ u
  have j (x : Point) (i : x∈band δ) :=
    h x.1 (oneTurn (Ico_subset_Icc_self i.1)) x.2 i.2.1 (i.2.2.trans_le u)
  refine ⟨?_,?_,?_⟩
  · intro x i
    exact ⟨(j x i).1,(j x i).2.1.trans_lt i.2.2⟩
  · intro x i y k e
    change inward c x.1 x.2=inward c y.1 y.2 at e
    have a := (j x i).2.1
    rw [e,(j y k).2.1] at a
    have m := oneTurn (Ico_subset_Icc_self k.1)
    apply Prod.ext _ a.symm
    symm
    apply l.oneCircuit k.1 i.1
    apply (j x i).2.2 _ m
    rw [e,l.normalLength m,a]
  intro z i
  obtain ⟨s,b,e⟩ := l.normalForm (interior_subset i.1)
  exact ⟨(s,depth c z),⟨b,l.depthPos i.1,i.2⟩,e.symm⟩

#print axioms RimConvergence.reach
#print axioms RimConvergence.collarChart
end Rhombus
