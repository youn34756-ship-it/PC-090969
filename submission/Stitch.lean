import TracePiece

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {a b s t : ℝ} {u : Point → ℝ} {S : Set Point} {D : ℝ}

variable {p q z : Point} {d E c L M α : ℝ} {v : TraceData}


theorem Piece.concat (i : Piece r S u d a b p q D) (j : Piece r S u d b c q z E) :
    Piece r S u d a c p z (D+E) := by
  refine ⟨i.lt.trans j.lt,i.rate,i.first,j.last,?_,?_,?_,?_⟩
  · intro t h
    rcases le_total t b with k|k
    · exact i.bound t ⟨h.1,k⟩
    exact j.bound t ⟨k,h.2⟩
  · intro t h
    rcases le_or_gt t b with k|k
    · exact i.mark t ⟨h.1,k⟩
    exact j.mark t ⟨k,h.2⟩
  · intro x h y f g
    rcases le_or_gt y b with m|m
    · exact i.runs x ⟨h.1,g.le.trans m⟩ y ⟨f.1,m⟩ g
    rcases le_or_gt b x with n|n
    · exact j.runs x ⟨n,h.2⟩ y ⟨m.le,f.2⟩ g
    exact (i.runs x ⟨h.1,n.le⟩ _ (right_mem_Icc.mpr i.lt.le) n).join
      (j.runs _ (left_mem_Icc.mpr j.lt.le) _ ⟨m.le,f.2⟩ m)
  rw [i.run.add j.run i.run.gInt j.run.gInt,mul_add,i.price,j.price]

def stitch (r v : TraceData) (b : ℝ) : TraceData where
  z t := if t≤b then r.z t else v.z t
  X t := if t≤b then r.X t else v.X t
  Y t := if t≤b then r.Y t else v.Y t
  g t := if t≤b then r.g t else v.g t
  d := r.d
  u := r.u

theorem fitLeft (r v : TraceData) (a b : ℝ) : Fits r (stitch r v b) a b :=
  ⟨rfl,fun _ i => ite_eq_left i.2,fun _ i => ite_eq_left i.2,fun _ i => ite_eq_left i.2,fun _ i => ite_eq_left i.2⟩

theorem fitRight (w : r.d=v.d) (h : r.z b=v.z b) (c : ℝ) : Fits v (stitch r v b) b c := by
  refine ⟨w,?_,fun _ i => ite_eq_right i.1.not_ge,fun _ i => ite_eq_right i.1.not_ge,
    fun _ i => ite_eq_right i.1.not_ge⟩
  intro t i
  rcases i.1.eq_or_lt with e|e
  · subst t
    exact (ite_eq_left le_rfl).trans h
  exact ite_eq_right e.not_ge

def realizable (S : Set Point) (u : Point → ℝ) (p q : Point) (D L : ℝ) :=
  0<L ∧ ∀ d>0, ∀ a b, d*(b-a)=L → ∃ r, Piece r S u d a b p q D

theorem realizable.add (i : realizable S u p q D L) (j : realizable S u q z E M) :
    realizable S u p z (D+E) (L+M) := by
  refine ⟨add_pos i.1 j.1,?_⟩
  intro d h a b k
  let t := a+L/d
  have e : d*(t-a)=L := by rw [show t=a+L/d from rfl,add_sub_cancel_left,mul_div_cancel₀ _ h.ne']
  obtain ⟨r,x⟩ := i.2 d h a t e
  obtain ⟨v,y⟩ := j.2 d h t b (by linarith)
  exact ⟨stitch r v t,(x.transfer (fitLeft _ _ _ _)).concat
    (y.transfer (fitRight (x.rate.trans y.rate.symm) (x.last.trans y.first.symm) _))⟩

#print axioms Piece.concat
#print axioms fitLeft
#print axioms fitRight
#print axioms realizable.add
end Rhombus
