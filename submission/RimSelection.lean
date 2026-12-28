import RimPeriod

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {F : ℕ → ℝ → ℝ} {B C δ : ℝ} {ξ : ℕ → ℝ}
  {g : ℝ → ℝ} {φ ψ : ℕ → ℕ}

theorem SmallOscillation.select (a : SmallOscillation F B C δ ξ) (p : StrictMono φ) :
    SmallOscillation (F ∘ φ) B C δ (ξ ∘ φ) :=
  ⟨a.positive,a.mass,a.radius,a.deficit.comp p.tendsto_atTop,fun j => a.ints (φ j),
    fun j => a.bound (φ j),fun j => a.variance (φ j)⟩

theorem RimLimit.select (r : RimLimit F φ g) (p : StrictMono ψ) :
    RimLimit F (φ ∘ ψ) g := by
  refine ⟨r.1.comp p,r.2.1,r.2.2.1.comp p.tendsto_atTop,?_⟩
  exact r.2.2.2.mono fun _ t => t.comp p.tendsto_atTop

theorem RimLimit.merge (r : RimLimit (F ∘ φ) ψ g) (p : StrictMono φ) :
    RimLimit F (φ ∘ ψ) g :=
  ⟨p.comp r.1,r.2.1,r.2.2.1,r.2.2.2⟩

def RimField (F : ℕ → ℝ → ℝ) (φ : ℕ → ℕ) (v : ℝ → ℝ) :=
  RimLimit F φ v ∧ (∃ L, LipschitzWith L v) ∧ Repeats v

theorem RimField.select (r : RimField F φ g) (p : StrictMono ψ) :
    RimField F (φ ∘ ψ) g := ⟨r.1.select p,r.2⟩

theorem SmallOscillation.extract (a : SmallOscillation F B C δ ξ)
    (p : ∀ j, Repeats (F j)) (s : StrictMono φ) :
    ∃ ψ g, StrictMono ψ ∧ RimField F (φ ∘ ψ) g := by
  obtain ⟨ψ,v,r,l,q⟩ := (a.select s).periodicLimit (fun j => p (φ j))
  exact ⟨ψ,v,r.1,r.merge s,⟨_,l⟩,q⟩

#print axioms SmallOscillation.select
#print axioms RimLimit.select
#print axioms RimLimit.merge
#print axioms RimField.select
#print axioms SmallOscillation.extract
end Rhombus
