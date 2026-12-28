import PolygonCut

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {a b : Point} {S : Set Point} {u : Point → ℝ} {D : ℝ}

def aimX (z t : Point) := (t.2-z.2)/(t.1-z.1)
def aimY (z t : Point) := (z.1-t.1)/(t.2-z.2)

theorem fractionTurn {x y a b : ℝ} (p : 0<x*y) (t : 0<b*x-a*y) :
    a/x < b/y := by
  apply lt_of_mul_lt_mul_right _ p.le
  have i : x≠0 := left_ne_zero_of_mul p.ne'
  have j : y≠0 := right_ne_zero_of_mul p.ne'
  rw [←mul_assoc,div_mul_cancel₀ _ i,mul_comm x y,←mul_assoc,div_mul_cancel₀ _ j]
  linarith

theorem Chain.turn (s : Chain S u a b D) {z : Point} (p : 0<u z) :
    ((∀ i ∈ S, ∀ j ∈ S, 0<(i.1-z.1)*(j.1-z.1)) → aimX z a < aimX z b) ∧
    ((∀ i ∈ S, ∀ j ∈ S, 0<(i.2-z.2)*(j.2-z.2)) → aimY z a < aimY z b) := by
  induction s with
  | @edge a b w i j v _ k =>
    have t : side a b z < 0 := by linarith [k z p,mul_pos v p]
    unfold side pairing at t
    constructor <;> intro h <;> apply fractionTurn (h _ i _ j) <;> linarith
  | join _ _ v w =>
    exact ⟨fun h => (v.1 h).trans (w.1 h),fun h => (v.2 h).trans (w.2 h)⟩

theorem forcedInterval {f : Point → ℝ} {c l : ℝ}
    (t : ∀ i ∈ S, |f i-c|≤l)
    (p : ¬∀ i ∈ S, ∀ j ∈ S, 0<(f i-f b)*(f j-f b)) :
    |f b-c|≤l := by
  rw [abs_le]
  constructor
  · by_contra! h
    apply p
    intro i u j v
    exact mul_pos (by linarith [(abs_le.mp (t _ u)).1]) (by linarith [(abs_le.mp (t _ v)).1])
  by_contra! h
  apply p
  intro i u j v
  exact mul_pos_of_neg_of_neg (by linarith [(abs_le.mp (t _ u)).2])
    (by linarith [(abs_le.mp (t _ v)).2])

theorem Chain.confined (s : Chain S u a a D) {z c : Point} {l : ℝ} (p : 0<u z)
    (t : ∀ i ∈ S, |i.1-c.1|≤l ∧ |i.2-c.2|≤l) :
    |z.1-c.1|≤l ∧ |z.2-c.2|≤l :=
  ⟨forcedInterval (f:=Prod.fst) (fun i h => (t i h).1) (fun w => lt_irrefl _ ((s.turn p).1 w)),
    forcedInterval (f:=Prod.snd) (fun i h => (t i h).2) (fun w => lt_irrefl _ ((s.turn p).2 w))⟩

#print axioms fractionTurn
#print axioms Chain.turn
#print axioms forcedInterval
#print axioms Chain.confined
end Rhombus
