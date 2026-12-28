import RimBending

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

variable {u : Point → ℝ}
open scoped ContDiff
local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
variable {χ f : Point → ℝ} {w b : Point} {A B : Form}

variable {P Q : Point → Form} {ρ : Point → ℝ}


structure Supported (f : Point → ℝ) : Prop where
  cont : Continuous f
  compact : HasCompactSupport f

theorem Supported.int (i : Supported f) : Integrable f :=
  i.cont.integrable_of_hasCompactSupport i.compact

theorem Supported.add (i : Supported f) (j : Supported u) :
    Supported (fun x => f x+u x) := ⟨i.cont.add j.cont,i.compact.add j.compact⟩

theorem Supported.sub (i : Supported f) (j : Supported u) :
    Supported (fun x => f x-u x) := ⟨i.cont.sub j.cont,i.compact.sub j.compact⟩

theorem Supported.mul (i : Supported f) (j : Continuous u) :
    Supported (fun x => u x*f x) := ⟨j.mul i.cont,i.compact.mul_left⟩

theorem Supported.half (i : Supported f) : Supported (fun x => f x/2) :=
  ⟨i.cont.div_const _,i.compact.comp_left (g:=fun a : ℝ => a/2) (by simp)⟩

theorem Supported.abs (i : Supported f) : Supported (fun x => |f x|) :=
  ⟨i.cont.abs,i.compact.comp_left (g:=fun a : ℝ => |a|) (by simp)⟩

theorem Supported.mom (i : Supported f) (w : Point) (j : ℕ) : Supported (moment w j f) := by
  refine ⟨momentCont i.cont w j,?_⟩
  let S := (fun p : Point × ℝ => p.1-p.2 • w) '' (tsupport f ×ˢ Twice)
  have a : IsCompact S := (IsCompact.prod i.compact isCompact_Icc).image (by fun_prop)
  apply HasCompactSupport.of_support_subset_isCompact a
  intro x e
  by_contra n
  apply e
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t m
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun k => n
    ⟨(x+t • w,t),⟨k,m⟩,add_sub_cancel_right _ _⟩))

theorem Supported.line (i : Supported f) (w : Point) : Supported (along w f) :=
  ⟨alongCont i.cont w,alongCompact i.compact w⟩

theorem Supported.mean (i : Supported f) (w : Point) : Supported (sweep w f) :=
  ((i.line w).add (i.line (-w))).half

theorem Supported.bound (i : Supported f) : ∃ C : ℝ, 0<C ∧ ∀ x, |f x|≤C := by
  obtain ⟨C,j⟩ := i.compact.exists_bound_of_continuous i.cont
  exact ⟨|C|+1,by positivity,fun x => by
    have d := j x
    rw [Real.norm_eq_abs] at d
    linarith [le_abs_self C]⟩

theorem Regular.ev (i : Regular P) (v : Point) : Supported (fun x => (P x).eval v) :=
  ⟨(i v).1,(i v).2⟩

theorem Regular.bil (i : Regular P) (v w : Point) : Supported (fun x => (P x).cross v w) :=
  ⟨(i.cross v w).1,(i.cross v w).2⟩

theorem Regular.tr (i : Regular P) : Supported (traceF P) := ⟨i.trace.1,i.trace.2⟩

theorem SmoothField.cc (k : SmoothField u) : Supported u := ⟨k.diff.continuous,k.compact⟩

#print axioms Supported.int
#print axioms Supported.add
#print axioms Supported.sub
#print axioms Supported.mul
#print axioms Supported.half
#print axioms Supported.abs
#print axioms Supported.mom
#print axioms Supported.line
#print axioms Supported.mean
#print axioms Supported.bound
#print axioms Regular.ev
#print axioms Regular.bil
#print axioms Regular.tr
#print axioms SmoothField.cc
end Rhombus
