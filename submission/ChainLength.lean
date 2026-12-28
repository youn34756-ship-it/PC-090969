import LineTrace

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {a b s t : ℝ} {u : Point → ℝ} {S : Set Point} {D : ℝ}

variable {p q z : Point} {d E c L M α : ℝ} {v : TraceData}


theorem linePiece {w : ℝ} (x : p∈S) (y : q∈S) (j : 0<w) (h : 0<L)
    (k : L^2=(p.1-q.1)^2+(q.2-p.2)^2) (v : ∀ z∈S, side p q z≤0)
    (f : ∀ z, 0<u z → side p q z+w*u z≤0) (e : 0<d) (m : d*(b-a)=L) :
    Piece (lineTrace p q L d a w) S u d a b p q (work p q w) := by
  have i := sub_pos.mp (pos_of_mul_pos_right (h.trans_eq m.symm) e.le)
  refine ⟨i,rfl,?_,?_,?_,fun t _ => lineMark j h k v f d a t,
    fun _ _ _ _ g => lineRun p q d a w h g,?_⟩
  · simp [lineTrace]
  · simp [lineTrace,m,div_self h.ne',add_comm p]
  · intro t g
    apply (convex_convexHull ℝ S).add_smul_sub_mem (subset_convexHull ℝ S x) (subset_convexHull ℝ S y)
    exact ⟨div_nonneg (mul_nonneg e.le (sub_nonneg.mpr g.1)) h.le,
      (div_le_one h).mpr (le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right g.2 _) e.le) m.le)⟩
  have z : FixedOn (lineTrace p q L d a w).g a b := fun _ _ => rfl
  rw [z.eval i,←mul_assoc,m,work]
  change L*(L/w)=_
  rw [←mul_div_assoc,←sq,k,show (p.1-q.1)^2=(q.1-p.1)^2 by ring]

theorem Chain.realize (h : Chain S u p q D) (m : 0<u z) :
    ∃ L, realizable S u p q D L := by
  induction h with
  | @edge p q w i j l k f =>
    have a : p≠q := by
      intro e
      subst q
      have g := f z m
      simp [side,pairing] at g
      exact (mul_pos l m).not_ge g
    have d : 0<(p.1-q.1)^2+(q.2-p.2)^2 := by
      by_contra! b
      apply a
      apply Prod.ext <;> nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (q.2-p.2)]
    have y := Real.sqrt_pos.mpr d
    exact ⟨_,y,fun _ v _ _ e => ⟨_,linePiece i j l y (Real.sq_sqrt d.le) k f v e⟩⟩
  | join _ _ i j =>
    obtain ⟨L,k⟩ := i
    obtain ⟨M,v⟩ := j
    exact ⟨_,k.add v⟩

theorem Chain.rescale (k : Chain S u p q D) (h : 0<α) :
    Chain S (fun z => α*u z) p q (α*D) := by
  induction k with
  | @edge a b w i j l m f =>
    rw [show α*work a b w=work a b (w/α) by unfold work;field_simp]
    apply Chain.edge i j (div_pos l h) m
    intro z p
    have x := f z (pos_of_mul_pos_right p h.le)
    rw [←mul_assoc,div_mul_cancel₀ _ h.ne']
    exact x
  | join _ _ i j => rw [mul_add];exact i.join j

#print axioms linePiece
#print axioms Chain.realize
#print axioms Chain.rescale
end Rhombus
