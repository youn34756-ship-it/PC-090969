import RepeatRun

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {a b s t : ℝ} {u : Point → ℝ} {S : Set Point} {D : ℝ}

variable {p q z : Point} {d E c L M α : ℝ} {v : TraceData}


def wrap (x : ℝ) := toIocMod (show (0:ℝ)<1/2 by norm_num) 0 x

theorem wrapMem (x : ℝ) : wrap x∈Ioc 0 (1/2) := by
  simpa [wrap] using toIocMod_mem_Ioc (show (0:ℝ)<1/2 by norm_num) 0 x

theorem wrapSelf (i : t∈Ioc 0 (1/2)) : wrap t=t :=
  (toIocMod_eq_self _).mpr (by rwa [zero_add])

theorem wrapPeriod : Function.Periodic wrap (1/2) := by
  intro x
  simp [wrap]

theorem wrapStart : wrap 0=1/2 := by
  rw [←wrapPeriod,zero_add]
  exact wrapSelf (right_mem_Ioc.mpr (by norm_num))

def repeatTrace (r : TraceData) (u : Point → ℝ) : TraceData :=
  ⟨r.z ∘ wrap,r.X ∘ wrap,r.Y ∘ wrap,r.g ∘ wrap,r.d,u⟩

theorem Piece.repeatFit (h : Piece r S u d 0 (1/2) p p D) :
    Fits r (repeatTrace r u) 0 (1/2) := by
  refine ⟨rfl,?_,fun _ i => congrArg _ (wrapSelf i),fun _ i => congrArg _ (wrapSelf i),
    fun _ i => congrArg _ (wrapSelf i)⟩
  intro t i
  change r.z (wrap t)=r.z t
  rcases i.1.eq_or_lt with e|e
  · rw [←e,wrapStart,h.first,h.last]
  rw [wrapSelf ⟨e,i.2⟩]

theorem Piece.cycle (h : Piece r S u d 0 (1/2) p p D) :
    Cycle (repeatTrace r u) :=
  ⟨fun _ => congrArg r.z (wrapPeriod _),fun _ => congrArg r.X (wrapPeriod _),
    fun _ => congrArg r.Y (wrapPeriod _),fun _ => congrArg r.g (wrapPeriod _),
    (h.transfer h.repeatFit).runs⟩

theorem plateConvex : Convex ℝ plate := by
  intro p i q j x y m n e
  change |p.1|+2*|p.2|≤2 at i
  change |q.1|+2*|q.2|≤2 at j
  change |x*p.1+y*q.1|+2*|x*p.2+y*q.2|≤2
  have w (a b : ℝ) : |x*a+y*b| ≤ x*|a|+y*|b| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg m,abs_of_nonneg n]
  linarith only [w p.1 q.1,w p.2 q.2,mul_le_mul_of_nonneg_left i m,mul_le_mul_of_nonneg_left j n,e]

theorem hullPlane {x y : ℝ} (v : ∀ z∈S, pairing x y p z≤0) :
    ∀ z∈convexHull ℝ S, pairing x y p z≤0 := by
  have k : Convex ℝ {z | pairing x y p z≤0} := by
    intro a i b j f g m n h
    change pairing x y p (f • a+g • b)≤0
    rw [pairAffine _ _ _ _ _ h]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos m i) (mul_nonpos_of_nonneg_of_nonpos n j)
  exact fun _ i => convexHull_min (fun _ h => v _ h) k i

#print axioms wrapMem
#print axioms wrapSelf
#print axioms wrapPeriod
#print axioms wrapStart
#print axioms Piece.repeatFit
#print axioms Piece.cycle
#print axioms plateConvex
#print axioms hullPlane
end Rhombus
