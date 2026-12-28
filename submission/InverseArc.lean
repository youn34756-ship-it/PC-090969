import ShortLift

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem RimConvergence.aligned (l : RimConvergence R φ c) :
    ∃ δ>0, ∀ s∈Twice, ∀ t∈Twice, |s-t|<δ → 1/2<c.X s*c.X t+c.Y s*c.Y t := by
  have x := l.rx.2.1.choose_spec.continuous
  have y := l.ry.2.1.choose_spec.continuous
  let S := (Twice ×ˢ Twice) ∩ {p | c.X p.1*c.X p.2+c.Y p.1*c.Y p.2≤1/2}
  have k : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (((x.comp continuous_fst).mul (x.comp continuous_snd)).add
      ((y.comp continuous_fst).mul (y.comp continuous_snd))) continuous_const)
  have d (p : ℝ × ℝ) (h : p∈S) : 0 < |p.1-p.2| := by
    apply abs_pos.mpr
    intro e
    have a : c.X p.1*c.X p.2+c.Y p.1*c.Y p.2≤1/2 := h.2
    rw [←sub_eq_zero.mp e,←sq,←sq,l.unit _ h.1.1] at a
    norm_num at a
  obtain ⟨δ,v,w⟩ := compactThreshold k (continuous_fst.sub continuous_snd).abs d
  exact ⟨δ,v,fun a i b j h => lt_of_not_ge fun q => h.not_ge (w (a,b) ⟨⟨i,j⟩,q⟩)⟩

theorem RimConvergence.shortInverse (l : RimConvergence R φ c) :
    ∃ K>0, ∀ s∈Twice, ∀ t∈Twice, s<t → t-s≤1/4 →
      t-s≤K*dist (c.z s) (c.z t) := by
  obtain ⟨δ,v,w⟩ := l.aligned
  let S := ((Twice ×ˢ Twice) ∩ {p | δ≤p.2-p.1}) ∩ {p | p.2-p.1≤1/4}
  have k : IsCompact S := ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst))).inter_right
      (isClosed_le (continuous_snd.sub continuous_fst) continuous_const)
  have h (p : ℝ × ℝ) (i : p∈S) : 0<dist (c.z p.1) (c.z p.2) :=
    dist_pos.mpr (l.distinct i.1.1.1 i.1.1.2 (sub_pos.mp (v.trans_le i.1.2)) i.2)
  obtain ⟨b,u,r⟩ := compactThreshold k ((l.cont.comp continuous_fst).dist (l.cont.comp continuous_snd)) h
  have a := l.speedGood
  refine ⟨max (1/b) (4/c.d),by positivity,?_⟩
  intro s i t j p q
  rcases le_or_gt δ (t-s) with e|e
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    have m : b≤dist (c.z s) (c.z t) := r (s,t) ⟨⟨⟨i,j⟩,e⟩,q⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ u]
    nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have d (r : ℝ) : HasDerivAt (tangentGap c s)
      (-c.Y s*(-(c.d*c.Y r))+c.X s*(c.d*c.X r)) r :=
    l.pairDerivative (-c.Y s) (c.X s) (c.z s) r
  obtain ⟨m,n,y⟩ := exists_hasDerivAt_eq_slope _ _ p
    (fun r _ => (d r).continuousAt.continuousWithinAt) (fun r _ => d r)
  have z := w s i m ⟨i.1.trans n.1.le,n.2.le.trans j.2⟩
    (abs_lt.mpr ⟨by linarith [n.2],by linarith [n.1]⟩)
  have f := pairDiff (a:= -c.Y s) (b:=c.X s) (by rw [neg_sq,add_comm,l.unit _ i])
    (c.z s) (c.z t) (c.z s)
  rw [dist_comm] at f
  rw [eq_div_iff (sub_pos.mpr p).ne'] at y
  rw [div_mul_eq_mul_div,le_div_iff₀ a]
  have o := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z.le a.le) (sub_pos.mpr p).le
  unfold tangentGap at y
  linarith only [o,y,(abs_le.mp f).2]

#print axioms RimConvergence.aligned
#print axioms RimConvergence.shortInverse
end Rhombus
