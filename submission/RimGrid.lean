import ArcDeviation

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

abbrev Cell := Σ n : ℕ, Fin n
def step (n : ℕ) : ℝ := 1/n
def tile (n i : ℕ) := arc (i*step n) (step n)
def tally (f : ℝ → ℝ) (c : Cell) := ∫ t in tile c.1 c.2, f t

theorem stepPos {n : ℕ} (p : 0<n) : 0<step n := by unfold step;positivity
theorem stepSpan {n : ℕ} (p : 0<n) : (n:ℝ)*step n=1 := by
  unfold step;field_simp

theorem tileEnd {n i : ℕ} (p : i<n) : (i:ℝ)*step n+step n ≤ 1 := by
  have q : 0<n := by omega
  have t := mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ n by exact_mod_cast p)
    (stepPos q).le
  rwa [add_mul,one_mul,stepSpan q] at t

theorem tileSub {n i : ℕ} (p : i<n) : tile n i ⊆ Rim :=
  arcSub (mul_nonneg (Nat.cast_nonneg _) (stepPos (by omega : 0<n)).le) (tileEnd p)

theorem tileSum {n : ℕ} (p : 0<n) {f : ℝ → ℝ} (h : IntegrableOn f Rim) :
    (∫ t in Rim, f t) = ∑ i ∈ Finset.range n, ∫ t in tile n i, f t := by
  let a := fun i : ℕ => i*step n
  have e (i) : a (i+1)=a i+step n := by simp [a,add_mul]
  have k (i) : a i≤a (i+1) := by rw [e];exact le_add_of_nonneg_right (stepPos p).le
  have v (i) (hi : i<n) : IntervalIntegrable f volume (a i) (a (i+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (k i),e]
    exact h.mono_set (tileSub hi)
  have t := intervalIntegral.sum_integral_adjacent_intervals v
  rw [show a 0=0 by simp [a],show a n=1 from stepSpan p,intervalIntegral.integral_of_le zero_le_one] at t
  refine t.symm.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [intervalIntegral.integral_of_le (k i),e]
  rfl

variable {F : ℕ → ℝ → ℝ} {B C : ℝ}

theorem ArcControl.diagonal (h : ArcControl F B C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ c : Cell, CauchySeq (fun j => tally (F (φ j)) c) := by
  have p (j : ℕ) : tally (F j) ∈ Icc (fun _ => -B) (fun _ => B) := by
    have v (c : Cell) : |tally (F j) c| ≤ B := by
      apply abs_integral_le_integral_abs.trans
      exact (setIntegral_mono_set (h.ints j).abs
        (Eventually.of_forall fun x => abs_nonneg _) (Eventually.of_forall (tileSub c.2.isLt))).trans
        (h.bound j)
    exact ⟨fun i => (abs_le.mp (v i)).1,fun i => (abs_le.mp (v i)).2⟩
  obtain ⟨_,_,φ,u,t⟩ := isCompact_Icc.tendsto_subseq p
  exact ⟨φ,u,fun c => (tendsto_pi_nhds.mp t c).cauchySeq⟩

#print axioms stepPos
#print axioms stepSpan
#print axioms tileEnd
#print axioms tileSub
#print axioms tileSum
#print axioms ArcControl.diagonal
end Rhombus
