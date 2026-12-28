import DepthDeficit

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


variable {a b x y h r : ℝ}

theorem shifted (_k : Continuous g) (p : x≤y) (h : ℝ) :
    swept x (fun z => g (z+h)) y=swept (x+h) g (y+h) := by
  have d := intervalIntegral.integral_comp_add_right (a:=x) (b:=y) g h
  rw [intervalIntegral.integral_of_le p,intervalIntegral.integral_of_le
    (add_le_add_left p h)] at d
  exact d

theorem arcIntCont (k : Continuous g) (x y : ℝ) : IntegrableOn g (Ioc x y) :=
  (k.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem RimConvergence.defMono (l : RimConvergence R φ c)
    (i : 0≤a) (j : b≤1) (u : a≤x) (v : y≤b) (p : 0<r) :
    swept x (deficit c r) y ≤ swept a (deficit c r) b := by
  apply setIntegral_mono_set (arcIntCont (l.defCont r) _ _) _ (Eventually.of_forall
    (Ioc_subset_Ioc u v))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t m
  exact l.defPos p.le (s:=t) ⟨i.trans m.1.le,m.2.trans j⟩

theorem RimConvergence.finiteShift (l : RimConvergence R φ c) :
    ∃ K>0, ∀ a b x y h r : ℝ, 0≤a → b≤1 → a≤x → x≤y → 0<h → y+h≤b → 0<r →
    r*|swept (x+h) c.g (y+h)-swept x c.g y| ≤
      2*swept a (deficit c r) b+(y-x)*(K*h^2) := by
  obtain ⟨K,d,w⟩ := l.defGap
  refine ⟨K,d,?_⟩
  intro a b x y h r i j u v f m p
  have k := l.defCont r
  have z := arcIntCont k x y
  have q : Continuous (fun t => t+h) := continuous_id.add continuous_const
  have n := arcIntCont (g:=fun t => deficit c r (t+h)) (k.comp q) x y
  have o := arcIntCont (g:=fun _ => K*h^2) continuous_const x y
  have A := arcIntCont (g:=fun t => c.g (t+h)) (l.gCont.comp q) x y
  have B := arcIntCont l.gCont x y
  rw [←shifted l.gCont v]
  unfold swept
  rw [←integral_sub A B,←abs_of_pos p,←abs_mul,←integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  have F := setIntegral_mono_on ((A.sub B).const_mul r).abs ((z.add n).add o) measurableSet_Ioc
    (fun t e => by
      change |r*(c.g (t+h)-c.g t)| ≤ deficit c r t+deficit c r (t+h)+K*h^2
      rw [abs_mul,abs_of_pos p,abs_sub_comm]
      have D := w t ⟨by linarith [e.1],by linarith [e.2]⟩ (t+h)
        ⟨by linarith [e.1],by linarith [e.2]⟩ r p
      rwa [add_sub_cancel_left] at D)
  apply F.trans
  rw [abs_of_pos p,integral_add' (z.add n) o,integral_add' z n,setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr v),smul_eq_mul]
  refine add_le_add ?_ le_rfl
  rw [two_mul]
  exact add_le_add (l.defMono i j u (by linarith) p)
    ((shifted k v h).le.trans (l.defMono i j (by linarith) m p))

#print axioms shifted
#print axioms arcIntCont
#print axioms RimConvergence.defMono
#print axioms RimConvergence.finiteShift
end Rhombus
