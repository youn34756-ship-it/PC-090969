import RimFromChain

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

open Real
variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t a b x y : ℝ} {z : Point}


theorem efficientExists : ∃ R, Efficient R := by
  have q (j : ℕ) : ∃ r, NearOptimal r ∧ optimum-1/((j:ℝ)+1)≤mass r.u := by
    have w : max (optimum/2) (optimum-1/((j:ℝ)+1)) < optimum :=
      max_lt (by linarith [optimum_pos]) (sub_lt_self _ (by positivity))
    obtain ⟨a,i,h⟩ := exists_lt_of_lt_csSup (s:=achievable) ⟨0,mem_insert _ _⟩ w
    obtain ⟨r,k,e⟩ := highTrace i (max_lt_iff.mp h).1
    exact ⟨r,k,((max_lt_iff.mp h).2.le.trans_eq e.symm)⟩
  choose R h using q
  refine ⟨R,fun j => (h j).1,?_⟩
  have m := (tendsto_const_nhds (x:=optimum)).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [sub_zero] at m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le m tendsto_const_nhds
    (fun j => (h j).2) (fun j => (h j).1.upper)

theorem extremalExists : ∃ R φ c, RimConvergence R φ c := by
  obtain ⟨R,k⟩ := efficientExists
  obtain ⟨φ,c,l⟩ := k.extract
  exact ⟨R,φ,c,l⟩

theorem extremalStructure :
    ∃ R φ c, RimConvergence R φ c ∧ IsCompact (body c) ∧ Convex ℝ (body c) ∧
    body c ⊆ plate ∧ (interior (body c)).Nonempty ∧
    BijOn c.z (Ico 0 (1/2)) (frontier (body c)) ∧
    ConcaveOn ℝ (body c) (envelope c c.g) ∧
    mass (envelope c c.g)=optimum ∧ c.d*swept 0 c.g (1/2)=1 ∧
    (∃ ρ>0, ∀ δ, δ≤ρ → BijOn (tube c) (band δ) (collar c δ)) ∧
    (∀ ε>0, ∃ δ>0, ∀ t∈Twice, ∀ z, 0<envelope c c.g z →
      dist z (c.z t)<δ → DifferentiableAt ℝ (envelope c c.g) z →
      dist (fderiv ℝ (envelope c c.g) z) (c.grad t)<ε) ∧
    63*innerVolume c < 10*(c.d/2) ∧ ¬freeConstancy c ∧ ¬cubicLoss c := by
  obtain ⟨R,k⟩ := efficientExists
  obtain ⟨φ,c,l,i,j,m,n,z,f,h,w,b,u,_⟩ := k.rimLimit
  exact ⟨R,φ,c,l,i,j,m,n,z,f,h,w,b,u,l.distanceCost,l.freeSlopeVaries,l.notCubicLoss⟩

#print axioms efficientExists
#print axioms extremalExists
#print axioms extremalStructure
end Rhombus
