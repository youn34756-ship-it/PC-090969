import Semicircle

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {a b s t : ℝ} {u : Point → ℝ} {S : Set Point} {D : ℝ}


def chartAt (r : TraceData) (s t : ℝ) : Point :=
  (pairing (-r.Y s) (r.X s) (r.z s) (r.z t),
    -pairing (r.X s) (r.Y s) (r.z s) (r.z t))

theorem PreRim.chartSide (k : PreRim r) (s a b : ℝ) :
    side (r.z s) (r.z a) (r.z b) =
      (chartAt r s a).2*(chartAt r s b).1-(chartAt r s a).1*(chartAt r s b).2 := by
  simp only [side,pairing,chartAt]
  linear_combination -(((r.z a).2-(r.z s).2)*((r.z b).1-(r.z s).1) +
    ((r.z s).1-(r.z a).1)*((r.z b).2-(r.z s).2))*(k.unit s)

theorem PreRim.upper (k : PreRim r) (m : optimum/2<mass r.u)
    (i : s<t) (j : t<s+1/2) : Upper (chartAt r s t) := by
  refine ⟨neg_nonneg.mpr (k.normals _ _),?_⟩
  intro h e
  apply k.simple m i j
  simp only [chartAt,pairing,neg_eq_zero] at h e
  apply Prod.ext
  · linear_combination ((r.z t).1-(r.z s).1)*(k.unit s) - r.X s*h + r.Y s*e
  linear_combination ((r.z t).2-(r.z s).2)*(k.unit s) - r.Y s*h - r.X s*e

theorem FixedOn.restrict {f : ℝ → ℝ} (h : FixedOn f a b) (i : t∈Ioc a b) :
    FixedOn f a t := fun z j => (h z ⟨j.1,j.2.trans i.2⟩).trans (h t i).symm

theorem PreRim.straight (k : PreRim r) (x : FixedOn r.X a b) (y : FixedOn r.Y a b)
    (i : t∈Ioc a b) :
    r.z t = ((r.z a).1-r.d*(t-a)*r.Y b,(r.z a).2+r.d*(t-a)*r.X b) := by
  have h := (k.run _ _ i.1).position
  rw [traced,(x.restrict i).eval i.1,(y.restrict i).eval i.1,x t i,y t i] at h
  simpa only [mul_assoc] using h

theorem PreRim.chartInterpolation (k : PreRim r) (x : FixedOn r.X a b) (y : FixedOn r.Y a b)
    (i : t∈Icc a b) (s : ℝ) (p : a<b) :
    (b-a) • chartAt r s t = (b-t) • chartAt r s a+(t-a) • chartAt r s b := by
  rcases i.1.eq_or_lt with h|h
  · rw [←h,sub_self,zero_smul,add_zero]
  have u (o : Point) (A B : ℝ) :
      (b-a)*pairing A B o (r.z t) =
      (b-t)*pairing A B o (r.z a)+(t-a)*pairing A B o (r.z b) := by
    rw [k.straight x y ⟨h,i.2⟩,k.straight x y (right_mem_Ioc.mpr p)]
    simp only [pairing];ring
  apply Prod.ext
  · exact u _ _ _
  simp only [chartAt,Prod.smul_snd,Prod.snd_add,smul_eq_mul,mul_neg,←neg_add]
  rw [u]

#print axioms PreRim.chartSide
#print axioms PreRim.upper
#print axioms FixedOn.restrict
#print axioms PreRim.straight
#print axioms PreRim.chartInterpolation
end Rhombus
