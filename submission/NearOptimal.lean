import RimScale

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

structure NearOptimal (r : TraceData) : Prop extends PolygonRim r where
  high : optimum/2≤mass r.u

def slopeMin := optimum/256
def invBound := 1/slopeMin
def speedTop := 2/slopeMin
def speedBase := optimum/(4*speedTop)

theorem slopeMin_pos : 0<slopeMin := div_pos optimum_pos (by norm_num)
theorem invBound_pos : 0< invBound := div_pos one_pos slopeMin_pos
theorem speedTop_pos : 0<speedTop := div_pos (by norm_num) slopeMin_pos
theorem speedBase_pos : 0<speedBase := div_pos optimum_pos (mul_pos (by norm_num) speedTop_pos)

variable {r : TraceData}

theorem PolygonRim.twice (k : PolygonRim r) : r.d*(∫ t in Rim, r.g t)=2 := by
  have i := k.run 0 (1/2) (by norm_num)
  have j := k.run (1/2) 1 (by norm_num)
  have e := k.full (1/2)
  rw [show (1:ℝ)/2+1/2=1 by norm_num] at e
  change r.d*swept 0 r.g 1=2
  rw [i.add j i.gInt j.gInt,mul_add,k.normalize,e]
  norm_num

theorem NearOptimal.slope (k : NearOptimal r) (t : ℝ) : slopeMin≤r.g t := by
  unfold slopeMin
  linarith [k.high,k.slopeFloor t]

theorem NearOptimal.speedMax (k : NearOptimal r) : r.d≤speedTop := by
  have t := setIntegral_mono_on (constArcInt 0 1 slopeMin)
    (show IntegrableOn r.g (arc 0 1) volume by
      rw [Rhombus.arc,zero_add]
      exact (k.run 0 1 zero_lt_one).gInt) measurableSet_Ioc (fun s _ => k.slope s)
  rw [arcConst zero_lt_one,one_mul,Rhombus.arc,zero_add] at t
  rw [speedTop,le_div_iff₀ slopeMin_pos,←k.twice]
  exact mul_le_mul_of_nonneg_left t k.speed.le

theorem NearOptimal.speedMin (k : NearOptimal r) : speedBase≤r.d := by
  rw [speedBase,div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) speedTop_pos)]
  nlinarith [k.high,k.smallMass,k.speedMax,k.speed]

theorem NearOptimal.inverse (k : NearOptimal r) (t : ℝ) : reciprocal r.g t≤ invBound := by
  rw [reciprocal,invBound,one_div]
  exact (inv_le_inv₀ (k.pos _) slopeMin_pos).mpr (k.slope t)

theorem NearOptimal.inverseMean (k : NearOptimal r) (x : ℝ) {h : ℝ} (p : 0<h) :
    arcMean (reciprocal r.g) x h ≤ invBound := by
  have t := setIntegral_mono_on (k.arc (x:=x) p).bi (constArcInt x h invBound)
    measurableSet_Ioc (fun t _ => k.inverse t)
  rw [arcConst p,arcIntegral p] at t
  exact le_of_mul_le_mul_left t p

#print axioms slopeMin_pos
#print axioms invBound_pos
#print axioms speedTop_pos
#print axioms speedBase_pos
#print axioms PolygonRim.twice
#print axioms NearOptimal.slope
#print axioms NearOptimal.speedMax
#print axioms NearOptimal.speedMin
#print axioms NearOptimal.inverse
#print axioms NearOptimal.inverseMean
end Rhombus
