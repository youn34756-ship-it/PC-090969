import NearOptimal

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData}

def uniformC := oscConstant speedBase speedTop invBound
def logMass := 2/speedBase+invBound

theorem uniformC_pos : 0<uniformC := by
  have a := speedBase_pos
  have b := invBound_pos
  have c := speedTop_pos
  have d := optimum_pos
  unfold uniformC oscConstant
  positivity

theorem logMass_pos : 0<logMass := by
  have i := invBound_pos
  have j := speedBase_pos
  unfold logMass
  positivity

theorem NearOptimal.logEstimate (k : NearOptimal r) (t : ℝ) :
    |Real.log (r.g t)| ≤ r.g t + invBound := by
  have a := Real.log_le_sub_one_of_pos (k.pos t)
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr (k.pos t))
  rw [Real.log_inv] at b
  have j := k.inverse t
  unfold reciprocal at j
  apply abs_le.mpr
  constructor <;> linarith [k.pos t,invBound_pos]

theorem NearOptimal.logBound (k : NearOptimal r) :
    (∫ t in Rim, |Real.log (r.g t)|)≤logMass := by
  have t := k.run 0 1 zero_lt_one
  have b := integrableOn_const (C:=invBound) (μ:=volume) (s:=Ioc (0:ℝ) 1)
    (by simp [Real.volume_Ioc])
  have u := setIntegral_mono_on (t.int (fun _ _ g => |Real.log g|)) (t.gInt.add b)
    measurableSet_Ioc (fun s _ => k.logEstimate s)
  change (∫ s in Rim, |Real.log (r.g s)|)≤∫ s in Rim, r.g s + invBound at u
  rw [integral_add t.gInt b,setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,sub_zero,
    max_eq_left zero_le_one,one_mul] at u
  refine u.trans (add_le_add ?_ le_rfl)
  rw [le_div_iff₀ speedBase_pos,mul_comm,←k.twice]
  exact mul_le_mul_of_nonneg_right k.speedMin (integral_nonneg fun _ => (k.pos _).le)

theorem NearOptimal.chord (k : NearOptimal r) (x : ℝ) {h : ℝ} (p : 0<h) (v : h≤1/4) :
    h*defect x h r.X r.Y r.g ≤ uniformC*(h^3+(optimum-mass r.u)) :=
  k.estimate p (by linarith) speedBase_pos k.speedMin k.speedMax (k.inverseMean _ p)

theorem normalTotal {f : ℝ → ℝ} (i : IntegrableOn f Rim) (v : ∀ t, |f t|≤1) :
    (∫ t in Rim, |f t|) ≤ 1 := by
  have t := setIntegral_mono_on i.abs (integrableOn_const (C:=(1:ℝ))
    (by simp [Rim,Real.volume_Ioc])) measurableSet_Ioc (fun t _ => v t)
  simpa [Rim,setIntegral_const,Real.volume_real_Ioc] using t

#print axioms uniformC_pos
#print axioms logMass_pos
#print axioms NearOptimal.logEstimate
#print axioms NearOptimal.logBound
#print axioms NearOptimal.chord
#print axioms normalTotal
end Rhombus
