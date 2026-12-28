import CapChain

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {v : Cap} {p : Panel} {e : Face} {fs : List Face} {x y z : Point} {f : Plane}


theorem strictInside {fs : List Face} (h : ∀ e∈fs, side e.a e.b z<0) :
    z∈interior (insideFaces fs) := by
  rw [mem_interior_iff_mem_nhds]
  induction fs with
  | nil => simp [insideFaces]
  | cons e fs ih =>
    have u := ih (fun a j => h a (List.mem_cons_of_mem _ j))
    have v : Continuous (side e.a e.b) := by unfold side pairing;fun_prop
    have w : ∀ᶠ x in 𝓝 z, side e.a e.b x < 0 :=
      v.continuousAt.eventually (gt_mem_nhds (h _ List.mem_cons_self))
    apply mem_of_superset (inter_mem u w)
    rintro x ⟨a,b⟩ f j
    rcases List.mem_cons.mp j with rfl|j
    · exact b.le
    exact a f j

namespace Example

def A : Point := (1,0)
def B : Point := (0,1)
def C : Point := (-1,0)
def D : Point := (0,-1)
def P : Plane := ⟨(-1,-1),1⟩
def Q : Plane := ⟨(1,-1),1⟩
def R : Plane := ⟨(1,1),1⟩
def S : Plane := ⟨(-1,1),1⟩
def walls : List Face := [⟨A,B,P⟩,⟨B,C,Q⟩,⟨C,D,R⟩,⟨D,A,S⟩]
def tent (z : Point) := max 0 (1-(|z.1|+|z.2|))

theorem baseEq (z : Point) : z∈insideFaces walls ↔ |z.1|+|z.2|≤1 := by
  simp [insideFaces,walls,side,pairing,A,B,C,D]
  constructor
  · rintro ⟨a,b,c,d⟩
    rcases le_total 0 z.1 with i|i <;> rcases le_total 0 z.2 with j|j
    all_goals first | rw [abs_of_nonneg i] | rw [abs_of_nonpos i]
    all_goals first | rw [abs_of_nonneg j] | rw [abs_of_nonpos j]
    all_goals linarith
  intro h
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith [le_abs_self z.1,neg_le_abs z.1,le_abs_self z.2,neg_le_abs z.2]

theorem diamond : Polygon walls := by
  refine ⟨⟨A,.cons ⟨A,B,P⟩ (.cons ⟨B,C,Q⟩ (.cons ⟨C,D,R⟩ (.cons ⟨D,A,S⟩ (.nil _))))⟩,?_,⟨0,strictInside ?_⟩⟩
  · simp only [walls,List.mem_cons,List.not_mem_nil,or_false]
    rintro e (rfl|rfl|rfl|rfl) <;> norm_num [baseEq,A,B,C,D,walls,insideFaces,side,pairing]
  norm_num [walls,side,pairing,A,B,C,D]

theorem diamondPlate : insideFaces walls⊆plate := by
  intro z j
  change |z.1|+2*|z.2|≤2
  linarith [(baseEq z).mp j,abs_nonneg z.1]

end Example

#print axioms strictInside
#print axioms Example.baseEq
#print axioms Example.diamond
#print axioms Example.diamondPlate
end Rhombus
