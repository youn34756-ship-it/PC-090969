import RimSelection

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {X Y G : ℕ → ℝ → ℝ} {a b c : ℝ → ℝ} {φ : ℕ → ℕ}

theorem unitNormal (u : RimField X φ a) (v : RimField Y φ b)
    (p : ∀ j, ∀ᵐ t ∂volume.restrict Rim, X j t ^ 2 + Y j t ^ 2 = 1) :
    ∀ t ∈ Icc (0:ℝ) 1, a t ^ 2 + b t ^ 2 = 1 := by
  have z : (fun t => a t ^ 2 + b t ^ 2) =ᵐ[volume.restrict Rim] fun _ => (1:ℝ) := by
    filter_upwards [u.1.2.2.2,v.1.2.2.2,ae_all_iff.mpr p] with t f g h
    have k := (f.pow 2).add (g.pow 2)
    exact tendsto_nhds_unique k (tendsto_const_nhds.congr'
      (Eventually.of_forall fun j => (h (φ j)).symm))
  rw [show Rim=Ioc (0:ℝ) 1 from rfl,Measure.restrict_congr_set Ioc_ae_eq_Icc] at z
  have f := u.2.1.choose_spec.continuous
  have g := v.2.1.choose_spec.continuous
  exact fun _ t => Measure.eqOn_of_ae_eq z ((f.pow 2).add (g.pow 2)).continuousOn
    continuousOn_const (by rw [interior_Icc,closure_Ioo (by norm_num : (0:ℝ)≠1)]) t

def RimHyp (F : ℕ → ℝ → ℝ) :=
  (∃ B C δ ξ, SmallOscillation F B C δ ξ) ∧ ∀ j, Repeats (F j)

theorem rimCompactness (x : RimHyp X) (y : RimHyp Y)
    (z : RimHyp (fun j t => Real.log (G j t)))
    (p : ∀ j, ∀ᵐ t ∂volume.restrict Rim, X j t ^ 2 + Y j t ^ 2 = 1)
    (q : ∀ j, ∀ᵐ t ∂volume.restrict Rim, 0<G j t) :
    ∃ φ a b c, StrictMono φ ∧ RimField X φ a ∧ RimField Y φ b ∧
      RimField (fun j t => Real.log (G j t)) φ c ∧
      (∀ t ∈ Icc (0:ℝ) 1, a t ^ 2 + b t ^ 2 = 1) ∧
      (∀ᵐ t ∂volume.restrict Rim, Tendsto (fun j => G (φ j) t) atTop (𝓝 (Real.exp (c t)))) := by
  obtain ⟨⟨_,_,_,_,i⟩,r⟩ := x
  obtain ⟨⟨_,_,_,_,j⟩,s⟩ := y
  obtain ⟨⟨_,_,_,_,k⟩,t⟩ := z
  obtain ⟨α,a,h,u⟩ := i.extract r (strictMono_id (α:=ℕ))
  obtain ⟨β,b,l,v⟩ := j.extract s h
  obtain ⟨γ,c,m,w⟩ := k.extract t (h.comp l)
  have d := u.select (l.comp m)
  have e := v.select m
  refine ⟨(α ∘ β) ∘ γ,a,b,c,w.1.1,d,e,w,unitNormal d e p,?_⟩
  filter_upwards [w.1.2.2.2,ae_all_iff.mpr q] with t f g
  exact (Real.continuous_exp.continuousAt.tendsto.comp f).congr'
    (Eventually.of_forall fun n => Real.exp_log (g _))

#print axioms unitNormal
#print axioms rimCompactness
end Rhombus
