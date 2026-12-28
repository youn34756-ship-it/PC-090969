import ChainProjection

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {s t : ℝ}

theorem PolygonRim.axes (k : PolygonRim r) (t : ℝ) : |r.X t|≤1 ∧ |r.Y t|≤1 := by
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [k.unit t,sq_nonneg (r.X t),sq_nonneg (r.Y t)]

theorem lengthIntegral {f : ℝ → ℝ} (i : IntegrableOn f (Ioc s t))
    (h : s≤t) (v : ∀ x, |f x|≤1) : |swept s f t| ≤ t-s := by
  have c := integrableOn_const (C:=(1:ℝ)) (s:=Ioc s t) (μ:=volume) (by simp [Real.volume_Ioc])
  have l := (abs_integral_le_integral_abs.trans
    (setIntegral_mono_on i.abs c measurableSet_Ioc (fun x _ => v x)))
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h),smul_eq_mul,mul_one] at l
  exact l

theorem PolygonRim.diameter (k : PolygonRim r) (p : s≤t) :
    |(r.z t).1-(r.z s).1|≤r.d*(t-s) ∧ |(r.z t).2-(r.z s).2|≤r.d*(t-s) := by
  rcases p.eq_or_lt with e|q
  · simp [e]
  have i := k.run s t q
  rw [i.position]
  simp only [traced,sub_sub_cancel_left,abs_neg,
    add_sub_cancel_left,abs_mul,abs_of_pos k.speed]
  exact ⟨mul_le_mul_of_nonneg_left (lengthIntegral (i.int (fun _ y _ => y)) p
    (fun u => (k.axes u).2)) k.speed.le,
    mul_le_mul_of_nonneg_left (lengthIntegral (i.int (fun x _ _ => x)) p
    (fun u => (k.axes u).1)) k.speed.le⟩

def nearbyBox (r : TraceData) :=
  Icc ((r.z 0).1-r.d/2) ((r.z 0).1+r.d/2) ×ˢ Icc ((r.z 0).2-r.d/2) ((r.z 0).2+r.d/2)

theorem PolygonRim.localBox (k : PolygonRim r) {z : Point} (p : 0<r.u z) :
    z ∈ nearbyBox r := by
  have t : ∀ i ∈ r.z '' Icc 0 (0+1/2), |i.1-(r.z 0).1|≤r.d/2 ∧ |i.2-(r.z 0).2|≤r.d/2 := by
    rintro _ ⟨i,h,rfl⟩
    have e : r.d*(i-0)≤r.d/2 := by nlinarith [h.2,k.speed]
    exact ⟨(k.diameter h.1).1.trans e,(k.diameter h.1).2.trans e⟩
  obtain ⟨a,b⟩ := (k.chain 0).confined p (c:=r.z 0) t
  rw [abs_le] at a b
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

#print axioms PolygonRim.axes
#print axioms lengthIntegral
#print axioms PolygonRim.diameter
#print axioms PolygonRim.localBox
end Rhombus
