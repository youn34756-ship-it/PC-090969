import DepthSets

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


theorem RimConvergence.width (l : RimConvergence R φ c) (p : 0≤t)
    {w : Point} (i : z∈levelCore c t) (j : w∈levelCore c t)
    (u : a^2+b^2=1) : proj a b z-proj a b w+2*t≤variation c a b/2 := by
  have d : (-a)^2+(-b)^2=1 := by simpa
  obtain ⟨r,m,e⟩ := l.projPeak (l.roll p i u) u
  obtain ⟨v,n,f⟩ := l.projPeak (l.roll p j d) d
  have h := (mul_le_mul_of_nonneg_left (le_abs_self _)
    (by norm_num : (0:ℝ)≤2)).trans (l.projVariation n m a b)
  simp only [drift,proj] at e f h ⊢
  linarith only [e,f,h,congrArg (fun x => t*x) u]

def plateRadius : ℝ := 2/√5

theorem sqrtFive : (√5:ℝ)^2=5 := sq_sqrt (by norm_num)
theorem fivePos : (0:ℝ)<√5 := by positivity
theorem radiusPos : 0<plateRadius := by unfold plateRadius;positivity
theorem radiusEq : √5*plateRadius=2 := mul_div_cancel₀ _ fivePos.ne'
theorem radiusSq : plateRadius^2=4/5 := by rw [plateRadius,div_pow,sqrtFive];norm_num

theorem RimConvergence.levelWall (l : RimConvergence R φ c) (p : 0≤t)
    (i : z∈levelCore c t) : |z.1|+2*|z.2| ≤ √5*(plateRadius-t) := by
  have f (x : ℝ) : ∃ a : ℝ, |a|=1 ∧ a*x=|x| := by
    rcases le_total 0 x with k|k
    · exact ⟨1,abs_one,by simp [abs_of_nonneg k]⟩
    exact ⟨-1,by norm_num,by simp [abs_of_nonpos k]⟩
  obtain ⟨a,r,e⟩ := f z.1
  obtain ⟨b,s,d⟩ := f z.2
  have x : a^2=1 := by rw [←sq_abs,r,one_pow]
  have y : b^2=1 := by rw [←sq_abs,s,one_pow]
  have u : (a/√5)^2+(2*b/√5)^2=1 := by rw [div_pow,div_pow,mul_pow,x,y,sqrtFive];norm_num
  let w := drift z (a/√5) (2*b/√5) t
  have v : |w.1|+2*|w.2|≤2 := l.inPlate (l.roll p i u)
  have h := le_abs_self (a*w.1)
  have k := le_abs_self (b*w.2)
  rw [abs_mul,r,one_mul] at h
  rw [abs_mul,s,one_mul] at k
  have q : a*w.1+2*(b*w.2) = |z.1|+2*|z.2|+√5*t := by
    simp only [w,drift]
    rw [←e,←d]
    have nz := fivePos.ne'
    field_simp
    linear_combination t*x+4*t*y-t*sqrtFive
  rw [mul_sub,radiusEq]
  linarith only [q,h,k,v]

theorem RimConvergence.levelRange (l : RimConvergence R φ c) (p : 0≤t)
    (k : (levelCore c t).Nonempty) : t≤plateRadius := by
  obtain ⟨z,h⟩ := k
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((by positivity : (0:ℝ)≤|z.1|+2*|z.2|).trans (l.levelWall p h)) fivePos)

#print axioms RimConvergence.width
#print axioms sqrtFive
#print axioms fivePos
#print axioms radiusPos
#print axioms radiusEq
#print axioms radiusSq
#print axioms RimConvergence.levelWall
#print axioms RimConvergence.levelRange
end Rhombus
