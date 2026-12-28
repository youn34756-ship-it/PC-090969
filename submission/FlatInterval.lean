import SlopeRigidity

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


def levelSlope (c : Curve) (a b s r : ℝ) :=
  min (c.g r) (max (c.g s) (c.g r - min (r-a) (b-r)))

def commonLine (c : Curve) (s t : ℝ) :=
  ∀ z, pairing (c.X s) (c.Y s) (c.z s) z = pairing (c.X t) (c.Y t) (c.z t) z

theorem RimConvergence.flatBound (l : RimConvergence R φ c) {a b : ℝ}
    (i : a∈Once) (j : b∈Once) (q : a<b) (h : s∈Twice)
    (w : ∀ r∈Ioo a b, commonLine c s r) : ∀ r∈Icc a b, c.g r≤c.g s := by
  let f := levelSlope c a b s
  have k : Continuous f := l.gCont.min (continuous_const.max (l.gCont.sub
    ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))))
  have m (r) : f r≤c.g r := min_le_left _ _
  have v (r) : 0<f r := lt_min (c.gpos _) (lt_max_of_lt_left (c.gpos s))
  have u (z) : envelope c c.g z≤envelope c f z := by
    apply toEnvelope
    intro r hr
    rcases (m r).eq_or_lt with e|e
    · unfold face; rw [e];exact fromEnvelope _ _ _ hr
    have d := (min_lt_iff.mp e).resolve_left (lt_irrefl _)
    obtain ⟨d₁,d₂⟩ := max_lt_iff.mp d
    obtain ⟨x,y⟩ := lt_min_iff.mp (show 0<min (r-a) (b-r) by linarith)
    have p := w r ⟨by linarith,by linarith⟩ z
    rcases le_or_gt (envelope c c.g z) 0 with t|t
    · exact t.trans (le_max_left _ _)
    apply le_max_of_le_right
    apply (envSupports t h).trans
    rw [p]
    have z₀ := envStrict t (fun t _ => c.gpos t) r hr
    exact mul_le_mul_of_nonpos_right (neg_le_neg (le_min d₁.le (le_max_left _ _))) z₀.le
  have d := l.rigid k v m u
  have e : Ioo a b ⊆ {r | c.g r ≤ c.g s} := by
    intro r hr
    have t : r ∈ Once := ⟨i.1.trans hr.1.le,hr.2.le.trans j.2⟩
    have y := d t
    change c.g r ≤ c.g s
    by_contra! p
    have z := lt_min (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)
    exact (ne_of_lt (min_lt_of_right_lt (a:=c.g r)
      (max_lt p (sub_lt_self (c.g r) z)))) y
  have x := closure_minimal e (isClosed_le l.gCont continuous_const)
  rw [closure_Ioo q.ne] at x
  exact fun _ r => x r

#print axioms RimConvergence.flatBound
end Rhombus
