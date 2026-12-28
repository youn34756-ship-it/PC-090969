import ChordDefect

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

structure TraceData where
  z : ℝ → Point
  X : ℝ → ℝ
  Y : ℝ → ℝ
  g : ℝ → ℝ
  d : ℝ
  u : Point → ℝ

def FixedOn (f : ℝ → ℝ) (a b : ℝ) := ∀ s ∈ Ioc a b, f s=f b

inductive Run (r : TraceData) : ℝ → ℝ → Prop
  | segment {a b : ℝ} (p : a<b) (x : FixedOn r.X a b) (y : FixedOn r.Y a b)
      (g : FixedOn r.g a b) (l : r.z b = ((r.z a).1-r.d*(b-a)*r.Y b,
        (r.z a).2+r.d*(b-a)*r.X b)) : Run r a b
  | join {a b c : ℝ} (s : Run r a b) (t : Run r b c) : Run r a c

variable {r : TraceData} {a b c : ℝ} {f : ℝ → ℝ}

theorem Run.lt (s : Run r a b) : a<b := by
  induction s with
  | segment p _ _ _ _ => exact p
  | join _ _ i j => exact i.trans j

theorem FixedOn.int (h : FixedOn f a b) : IntegrableOn f (Ioc a b) :=
  (integrableOn_const (C:=f b) (by simp [Real.volume_Ioc])).congr_fun
    (fun _ i => (h _ i).symm) measurableSet_Ioc

theorem FixedOn.eval (h : FixedOn f a b) (k : a<b) : swept a f b=(b-a)*f b := by
  have q : EqOn f (fun _ => f b) (Ioc a b) := fun _ i => h _ i
  rw [swept,setIntegral_congr_fun measurableSet_Ioc q,setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr k.le),smul_eq_mul]

theorem Run.int (s : Run r a b) (F : ℝ → ℝ → ℝ → ℝ) :
    IntegrableOn (fun t => F (r.X t) (r.Y t) (r.g t)) (Ioc a b) := by
  induction s with
  | segment p x y g _ =>
    apply FixedOn.int
    intro i j
    dsimp only
    rw [x i j,y i j,g i j]
  | join s t i j =>
    rw [←Ioc_union_Ioc_eq_Ioc s.lt.le t.lt.le]
    exact integrableOn_union.mpr ⟨i,j⟩

theorem Run.add (s : Run r a b) (t : Run r b c)
    (i : IntegrableOn f (Ioc a b)) (j : IntegrableOn f (Ioc b c)) :
    swept a f c=swept a f b+swept b f c := by
  unfold swept
  rw [←Ioc_union_Ioc_eq_Ioc s.lt.le t.lt.le,setIntegral_union
    (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i j]

theorem Run.position (s : Run r a b) :
    r.z b=traced a r.d r.X r.Y (r.z a) b := by
  induction s with
  | segment p x y _ l =>
    simp only [traced,x.eval p,y.eval p,←mul_assoc]
    exact l
  | join s t i j =>
    have l := s.add t (f:=r.X) (s.int (fun x _ _ => x)) (t.int (fun x _ _ => x))
    have k := s.add t (f:=r.Y) (s.int (fun _ y _ => y)) (t.int (fun _ y _ => y))
    rw [j,i]
    unfold traced
    rw [l,k]
    apply Prod.ext <;> dsimp <;> ring

#print axioms Run.lt
#print axioms FixedOn.int
#print axioms FixedOn.eval
#print axioms Run.int
#print axioms Run.add
#print axioms Run.position
end Rhombus
