import Chains

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {a b : Point} {S : Set Point} {u : Point → ℝ} {D : ℝ}

theorem joinEnergy {P Q W T D E : ℝ} (w : 0<W) (t : 0<T)
    (l : P^2≤2*W*D) (r : Q^2≤2*T*E) :
    (P+Q)^2 ≤ 2*(W+T)*(D+E) := by
  apply le_of_mul_le_mul_left _ (mul_pos w t)
  have i := mul_le_mul_of_nonneg_left l (show 0≤T*(W+T) by positivity)
  have j := mul_le_mul_of_nonneg_left r (show 0≤W*(W+T) by positivity)
  linarith only [i,j,sq_nonneg (T*P-W*Q)]

theorem Chain.geometry (f : Chain S u a b D) :
    ∃ P W : ℝ, 0<W ∧ length₁ a b≤P ∧ P^2≤2*W*D ∧
      ∀ z, 0<u z → side a b z+W*u z ≤ P^2 := by
  induction f with
  | @edge a b w _ _ p _ k =>
    refine ⟨length₁ a b,w,p,le_rfl,?_,fun z h => (k z h).trans (sq_nonneg _)⟩
    rw [length₁,work,mul_assoc,mul_div_cancel₀ _ p.ne']
    nlinarith [sq_nonneg (|b.1-a.1|-|b.2-a.2|),sq_abs (b.1-a.1),sq_abs (b.2-a.2)]
  | @join a b c D E _ _ l r =>
    obtain ⟨P,W,w,h,i,v⟩ := l
    obtain ⟨Q,T,t,k,j,y⟩ := r
    have m := (length₁_nonneg a b).trans h
    have n := (length₁_nonneg b c).trans k
    refine ⟨P+Q,W+T,by positivity,(length₁_tri a b c).trans (add_le_add h k),
      joinEnergy w t i j,?_⟩
    intro z e
    have q := (turnBound a b c z).trans (mul_le_mul h k (length₁_nonneg b c) m)
    linarith only [q,v z e,y z e,mul_nonneg m n]

theorem Chain.energy (f : Chain S u a b D) : 0≤D := by
  obtain ⟨P,W,w,_,e,_⟩ := f.geometry
  exact nonneg_of_mul_nonneg_right ((sq_nonneg P).trans e) (by positivity)

theorem Chain.height (f : Chain S u a a D) (z : Point) : u z≤2*D := by
  by_cases k : 0<u z
  · obtain ⟨P,W,w,_,e,v⟩ := f.geometry
    have j := (v z k).trans e
    simp only [side,pairing,sub_self,zero_mul,zero_add] at j
    apply le_of_mul_le_mul_left _ w
    linarith
  linarith [f.energy]

#print axioms joinEnergy
#print axioms Chain.geometry
#print axioms Chain.energy
#print axioms Chain.height
end Rhombus
