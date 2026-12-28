import RimPeriodic

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

/-- A counterclockwise polygon traced twice on the unit interval. At a vertex we
    take the normal and supporting slope of the incoming side. -/
structure PolygonRim (r : TraceData) : Prop where
  admissible : PlateFunction r.u
  speed : 0<r.d
  unit : ∀ t, r.X t^2+r.Y t^2=1
  pos : ∀ t, 0<r.g t
  run : ∀ a b, a<b → Run r a b
  period : Function.Periodic r.z (1/2)
  px : Function.Periodic r.X (1/2)
  py : Function.Periodic r.Y (1/2)
  pg : Function.Periodic r.g (1/2)
  inside : ∀ t, r.z t∈plate
  zero : ∀ t, r.u (r.z t)=0
  order : ∀ a b t, a≤b → b≤t → t≤a+1/2 → side (r.z a) (r.z b) (r.z t) ≤ 0
  normals : ∀ t s, pairing (r.X t) (r.Y t) (r.z t) (r.z s) ≤ 0
  support : ∀ t z, 0<r.u z → r.u z ≤ -r.g t*pairing (r.X t) (r.Y t) (r.z t) z
  normalize : r.d*swept 0 r.g (1/2)=1

variable {r : TraceData} {x h : ℝ}

theorem Run.gInt {a b : ℝ} (s : Run r a b) : IntegrableOn r.g (Ioc a b) :=
  s.int fun _ _ g => g

theorem PolygonRim.full (k : PolygonRim r) (a : ℝ) :
    r.d*swept a r.g (a+1/2)=1 := by
  have q := k.pg.intervalIntegral_add_eq a 0
  rw [zero_add,intervalIntegral.integral_of_le (by linarith : a≤a+1/2),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)] at q
  unfold swept
  rw [q]
  exact k.normalize

theorem PolygonRim.arc (k : PolygonRim r) (p : 0<h) :
    SupportedArc x h r.d r.X r.Y r.g (r.z x) r.u := by
  have l := k.run x (x+h) (by linarith)
  refine ⟨⟨p,l.int (fun a _ _ => a),l.int (fun _ b _ => b),l.gInt,
    l.int (fun _ _ g => g⁻¹),Eventually.of_forall k.pos,Eventually.of_forall k.unit⟩,
    k.speed,?_,k.zero x⟩
  filter_upwards [ae_restrict_mem (show MeasurableSet (Rhombus.arc x h) from measurableSet_Ioc)]
    with t j
  intro z a
  rw [←(k.run x t j.1).position]
  rcases a with rfl|a
  · rw [k.zero,neg_mul,←mul_neg]
    exact mul_nonneg (k.pos _).le (neg_nonneg.mpr (k.normals _ _))
  exact k.support _ _ a

#print axioms Run.gInt
#print axioms PolygonRim.full
#print axioms PolygonRim.arc
end Rhombus
