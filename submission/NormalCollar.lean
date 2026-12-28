import TangentControl

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


def inward (c : Curve) (s r : ℝ) : Point :=
  ((c.z s).1-r*c.X s,(c.z s).2-r*c.Y s)

def normalDot (c : Curve) (s t : ℝ) := c.X s*c.X t+c.Y s*c.Y t

theorem inwardPair (c : Curve) (s t r : ℝ) :
    pairing (c.X t) (c.Y t) (c.z t) (inward c s r) =
    pairing (c.X t) (c.Y t) (c.z t) (c.z s)-r*normalDot c s t := by
  simp only [pairing,inward,normalDot]
  ring

theorem RimConvergence.dotBounds (l : RimConvergence R φ c) (i : s∈Twice) (j : t∈Twice) :
    -1≤normalDot c s t ∧ normalDot c s t≤1 := by
  unfold normalDot
  constructor <;> nlinarith [l.unit _ i,l.unit _ j,sq_nonneg (c.X s+c.X t),sq_nonneg (c.Y s+c.Y t),
    sq_nonneg (c.X s-c.X t),sq_nonneg (c.Y s-c.Y t)]

theorem RimConvergence.interiorRadius (l : RimConvergence R φ c) :
    ∃ ρ>0, ∀ s∈Twice, ∀ r, 0<r → r<ρ → inward c s r∈interior (body c) := by
  have x := l.rx.2.1.choose_spec.continuous
  have y := l.ry.2.1.choose_spec.continuous
  let S := (Twice ×ˢ Twice) ∩ {p | normalDot c p.1 p.2≤0}
  have k : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (((x.comp continuous_fst).mul (x.comp continuous_snd)).add
      ((y.comp continuous_fst).mul (y.comp continuous_snd))) continuous_const)
  let f := fun p : ℝ × ℝ => -pairing (c.X p.2) (c.Y p.2) (c.z p.2) (c.z p.1)
  have u : Continuous f := (((x.comp continuous_snd).mul
    ((l.cont.fst.comp continuous_fst).sub (l.cont.fst.comp continuous_snd))).add
    ((y.comp continuous_snd).mul
    ((l.cont.snd.comp continuous_fst).sub (l.cont.snd.comp continuous_snd)))).neg
  have h (p) (i : p∈S) : 0<f p := by
    apply neg_pos.mpr
    apply (l.normals i.1.2 i.1.1).lt_of_ne
    intro a
    obtain ⟨b,d⟩ := l.sameNormal i.1.2 i.1.1 a
    have m : normalDot c p.1 p.2≤0 := i.2
    rw [normalDot,b,d,←sq,←sq,l.unit _ i.1.1] at m
    norm_num at m
  obtain ⟨ρ,d,w⟩ := compactThreshold k u h
  refine ⟨ρ,d,?_⟩
  intro s i r p q
  rw [l.interiorEq]
  apply l.positiveIff.mpr
  intro t j
  rw [inwardPair]
  rcases lt_or_ge 0 (normalDot c s t) with a|a
  · exact sub_neg.mpr ((l.normals j i).trans_lt (mul_pos p a))
  have v : ρ≤ -pairing (c.X t) (c.Y t) (c.z t) (c.z s) := w (s,t) ⟨⟨i,j⟩,a⟩
  linarith [mul_le_mul_of_nonneg_left (l.dotBounds i j).1 p.le]

#print axioms inwardPair
#print axioms RimConvergence.dotBounds
#print axioms RimConvergence.interiorRadius
end Rhombus
