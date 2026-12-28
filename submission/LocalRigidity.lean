import FreeArc

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

variable {u : Point → ℝ}
open scoped ContDiff
local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
variable {χ f : Point → ℝ} {w b : Point} {A B : Form}

variable {P Q : Point → Form} {ρ : Point → ℝ}

variable {m : Mask} {j : ℕ}
variable {C : ℝ}
variable {K : NNReal} {δ : ℝ}
variable {S : Set Point} {G : Point → Point} {a b₀ r : ℝ}

variable {L β : ℝ}
variable {D : NNReal}

variable {η ε : ℝ}

theorem RimConvergence.cubicOnArc (l : RimConvergence R φ c) (eq : pressure*optimum=10)
    (i : a≤b₀) (p : 0<δ) (e : freeArc c m a b₀ δ) : smallDeficit c a b₀ := by
  obtain ⟨K,k⟩ := l.envLip l.gCont
  obtain ⟨L,n,d⟩ := l.nearNormal
  obtain ⟨β,j,b⟩ := l.outerLower
  obtain ⟨C,g,o⟩ := m.feeBound
  obtain ⟨ρ,y,D,z⟩ := l.tubeInverse
  obtain ⟨σ,w,f⟩ := l.reach
  let M := tubeCost D L (2+2*K/β) C
  refine ⟨7+64*M,?_⟩
  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, 8*r<δ :=
    (continuousWithinAt_const.mul continuousWithinAt_id).eventually
      (gt_mem_nhds (by simpa using p : (8:ℝ)*0<δ))
  have h₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, C*(8*r)^2<1 :=
    (show Continuous (fun r : ℝ => C*(8*r)^2) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by norm_num : C*(8*(0:ℝ))^2<1))
  filter_upwards [h₁,h₂,Ioo_mem_nhdsGT y,Ioo_mem_nhdsGT w,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/32)] with r u v r₁ r₂ r₃
  have h : 0<8*r := by linarith [r₁.1]
  obtain ⟨η,t,s,ψ,o₁,o₂,o₃⟩ := l.thinTest r₁.1 h
  have near (x : Point) (b₁ : x∈thin a b₀ η r) : nearBand c ρ x := by
    have t₁ := e.1 b₁.1
    have t₂ := (half_pos t).trans_le b₁.2.1
    exact ⟨t₁,t₂,b₁.2.2.trans_lt r₁.2,(f _ t₁ _ t₂ (b₁.2.2.trans_lt r₂.2)).2.1⟩
  have q : regionOK m c (8*r) (thin a b₀ η r) := by
    intro x b₁
    exact ⟨e.1 b₁.1,(near x b₁).2.1.le,by linarith [b₁.2.2],e.2.2 x.1 b₁.1 _ h u⟩
  have m₁ : ∀ x∈thin a b₀ η r, ∀ y∈thin a b₀ η r,
      dist x y≤D*dist (tube c x) (tube c y) := by
    intro x i₁ y j₁
    apply z _ _ (near x i₁) (near y j₁)
    rw [abs_le]
    constructor <;> linarith [i₁.1.1,i₁.1.2,j₁.1.1,j₁.1.2,e.2.1]
  have m₂ := l.tubeEstimate eq k d n b j o₁ h o₂ (by linarith [r₃.2]) (thinCompact a b₀ η r)
    q m₁ o g v.le
  apply (l.thinIntegral (l.bending o₁.toSmoothField o₁.pos).inner e.1 i
    (by linarith [e.2.1]) r₁.1 o₃).trans
  unfold M
  linarith only [mul_le_mul_of_nonneg_left m₂ r₁.1.le]

#print axioms RimConvergence.cubicOnArc
end Rhombus
