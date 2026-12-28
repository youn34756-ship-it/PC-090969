import RimGrid

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {F : ℕ → ℝ → ℝ} {B C : ℝ} {φ : ℕ → ℕ}

theorem gridUniform (u : ∀ c : Cell, CauchySeq (fun j => tally (F (φ j)) c))
    (n : ℕ) {δ : ℝ} (d : 0<δ) :
    ∀ᶠ N : ℕ in atTop, ∀ i ∈ Finset.range n, ∀ j≥N, ∀ k≥N,
      |(∫ t in tile n i, F (φ j) t) - (∫ t in tile n i, F (φ k) t)| ≤ δ := by
  rw [Finset.eventually_all]
  intro i hi
  obtain ⟨m,w⟩ := Metric.cauchySeq_iff.mp (u ⟨n,i,Finset.mem_range.mp hi⟩) δ d
  filter_upwards [eventually_ge_atTop m] with N p
  intro j a k b
  have v := (w j (p.trans a) k (p.trans b)).le
  rw [Real.dist_eq] at v
  exact v

theorem ArcControl.cauchy (h : ArcControl F B C) (s : StrictMono φ)
    (u : ∀ c : Cell, CauchySeq (fun j => tally (F (φ j)) c)) {ε : ℝ} (e : 0<ε) :
    ∃ N, ∀ j≥N, ∀ k≥N, (∫ t in Rim, |F (φ j) t - F (φ k) t|) < ε := by
  have hp := h.pos
  have w : Tendsto (fun n => 3*C*step n) atTop (𝓝 0) := by
    simpa [step] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (3*C)
  obtain ⟨n,hn,t⟩ := ((eventually_gt_atTop (0:ℕ)).and (w.eventually (gt_mem_nhds e))).exists
  have d := stepPos hn
  obtain ⟨m,v⟩ := eventually_atTop.mp (s.tendsto_atTop.eventually (h.osc _ d))
  obtain ⟨N,a,b⟩ := ((eventually_ge_atTop m).and (gridUniform u n
    (by positivity : 0<C*step n^2))).exists
  refine ⟨N,?_⟩
  intro j hj k hk
  rw [tileSum hn (show IntegrableOn (fun t => |F (φ j) t - F (φ k) t|) Rim volume from
    ((h.ints (φ j)).sub (h.ints (φ k))).abs)]
  apply lt_of_le_of_lt _ t
  calc
    _ ≤ ∑ _i ∈ Finset.range n, 3*C*step n^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have x : 0≤(i:ℝ)*step n := by positivity
      have y := tileEnd (Finset.mem_range.mp hi)
      have l := v j (a.trans hj) _ x y
      have r := v k (a.trans hk) _ x y
      have g := b i hi j hj k hk
      unfold tile at g ⊢
      apply (arcDist ((h.ints (φ j)).mono_set (arcSub x y))
        ((h.ints (φ k)).mono_set (arcSub x y)) d).trans
      linarith only [l,r,g]
    _ = 3*C*step n := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [show (n:ℝ)*(3*C*step n^2)=(n*step n)*(3*C*step n) by ring,stepSpan hn,one_mul]

#print axioms gridUniform
#print axioms ArcControl.cauchy
end Rhombus
