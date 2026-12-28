import ForcedOrder

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {a b s t : ℝ} {u : Point → ℝ} {S : Set Point} {D : ℝ}


variable {p q : Point} {d : ℝ}

def marked (r : TraceData) (S : Set Point) (u : Point → ℝ) (t : ℝ) :=
  r.X t^2+r.Y t^2=1 ∧ 0<r.g t ∧
  (∀ z∈S, pairing (r.X t) (r.Y t) (r.z t) z≤0) ∧
  (∀ z, 0<u z → u z≤ -r.g t*pairing (r.X t) (r.Y t) (r.z t) z)

structure Piece (r : TraceData) (S : Set Point) (u : Point → ℝ) (d a b : ℝ)
    (p q : Point) (E : ℝ) : Prop where
  lt : a<b
  rate : r.d=d
  first : r.z a=p
  last : r.z b=q
  bound : ∀ t∈Icc a b, r.z t∈convexHull ℝ S
  mark : ∀ t∈Ioc a b, marked r S u t
  runs : ∀ s∈Icc a b, ∀ t∈Icc a b, s<t → Run r s t
  price : d*swept a r.g b=E

theorem Piece.run (h : Piece r S u d a b p q D) : Run r a b :=
  h.runs a (left_mem_Icc.mpr h.lt.le) b (right_mem_Icc.mpr h.lt.le) h.lt

structure Fits (r v : TraceData) (a b : ℝ) : Prop where
  speed : v.d=r.d
  pt : EqOn v.z r.z (Icc a b)
  fx : EqOn v.X r.X (Ioc a b)
  fy : EqOn v.Y r.Y (Ioc a b)
  fg : EqOn v.g r.g (Ioc a b)

variable {v : TraceData}

theorem Fits.sub (k : Fits r v a b) (i : a≤s) (j : t≤b) : Fits r v s t :=
  ⟨k.speed,k.pt.mono (Icc_subset_Icc i j),k.fx.mono (Ioc_subset_Ioc i j),
    k.fy.mono (Ioc_subset_Ioc i j),k.fg.mono (Ioc_subset_Ioc i j)⟩

theorem FixedOn.transfer {f g : ℝ → ℝ} (k : FixedOn f a b)
    (h : EqOn g f (Ioc a b)) : FixedOn g a b :=
  fun _ i => (h i).trans ((k _ i).trans (h (right_mem_Ioc.mpr (i.1.trans_le i.2))).symm)

theorem Fits.run (k : Fits r v a b) (h : Run r a b) : Run v a b := by
  induction h with
  | segment p x y g l =>
    refine Run.segment p (x.transfer k.fx) (y.transfer k.fy) (g.transfer k.fg) ?_
    rw [k.pt (right_mem_Icc.mpr p.le),k.pt (left_mem_Icc.mpr p.le),k.speed,
      k.fy (right_mem_Ioc.mpr p),k.fx (right_mem_Ioc.mpr p)]
    exact l
  | join i j m n => exact (m (k.sub le_rfl j.lt.le)).join (n (k.sub i.lt.le le_rfl))

theorem Piece.transfer (h : Piece r S u d a b p q D) (k : Fits r v a b) :
    Piece v S u d a b p q D := by
  refine ⟨h.lt,k.speed.trans h.rate,(k.pt (left_mem_Icc.mpr h.lt.le)).trans h.first,
    (k.pt (right_mem_Icc.mpr h.lt.le)).trans h.last,?_,?_,?_,?_⟩
  · intro t i;rw [k.pt i];exact h.bound t i
  · intro t i
    rw [marked,k.fx i,k.fy i,k.fg i,k.pt (Ioc_subset_Icc_self i)]
    exact h.mark _ i
  · intro x i y j l
    exact (k.sub i.1 j.2).run (h.runs x i y j l)
  rw [swept,setIntegral_congr_fun measurableSet_Ioc k.fg]
  exact h.price

#print axioms Piece.run
#print axioms Fits.sub
#print axioms FixedOn.transfer
#print axioms Fits.run
#print axioms Piece.transfer
end Rhombus
