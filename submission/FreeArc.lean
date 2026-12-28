import ThinRegion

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

theorem maskAround (i : x∈omega) : ∃ m : Mask, ∀ᶠ y in 𝓝 x, m.root y=1 := by
  obtain ⟨u,d,j,g,p,e⟩ := exists_contDiff_tsupport_subset (n:=⊤) (openPlate.mem_nhds i)
  let f : ℝ → ℝ := fun t => Real.smoothTransition (2*t)
  have a : f 0=0 := by simp [f]
  have k : SmoothField (f ∘ u) :=
    ⟨Real.smoothTransition.contDiff.comp (contDiff_const.mul g),j.comp_left a⟩
  let m : Mask := ⟨f ∘ u,k,(tsupport_comp_subset a u).trans d,
    fun y => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩⟩
  refine ⟨m,?_⟩
  have n : 1<2*u x := by rw [e];norm_num
  filter_upwards [(isOpen_lt continuous_const (continuous_const.mul g.continuous)).mem_nhds n]
    with y h
  exact Real.smoothTransition.one_of_one_le (le_of_lt h)

def freeArc (c : Curve) (m : Mask) (a b₀ δ : ℝ) :=
  Icc a b₀⊆Twice ∧ b₀-a≤1/4 ∧
    ∀ s∈Icc a b₀, ∀ h, 0<h → h<δ → ∀ x, dist x (c.z s)≤h/4 → coreMask m h x

theorem RimConvergence.chooseArc (l : RimConvergence R φ c) (i : t∈Ioo (0:ℝ) 1)
    (j : c.z t∈omega) :
    ∃ a b, 0≤a ∧ a<t ∧ t<b ∧ b≤1 ∧ ∃ m δ, 0<δ ∧ freeArc c m a b δ := by
  obtain ⟨m,n⟩ := maskAround j
  obtain ⟨d,p,q⟩ := Metric.eventually_nhds_iff.mp n.eventually_nhds
  obtain ⟨r,u,e⟩ := Metric.continuousAt_iff.mp (l.cont.continuousAt (x:=t)) (d/2) (by positivity)
  obtain ⟨w,k,g⟩ := exists_between (lt_min u
    (lt_min i.1 (lt_min (sub_pos.mpr i.2) (by norm_num : (0:ℝ)<1/8))))
  have gr := (lt_min_iff.mp g).1
  obtain ⟨a,f⟩ := lt_min_iff.mp (lt_min_iff.mp g).2
  obtain ⟨b,z⟩ := lt_min_iff.mp f
  refine ⟨t-w,t+w,by linarith,by linarith,by linarith,by linarith,m,d/4,by positivity,
    Icc_subset_Icc (by linarith) (by linarith),by linarith,?_⟩
  intro s h v v₀ v₁ x r₁ y r₂
  apply q
  have j₁ := e (show dist s t<r by rw [Real.dist_eq,abs_lt];constructor <;> linarith [h.1,h.2])
  linarith only [r₁,r₂,v₁,j₁,p,dist_triangle y x (c.z s),dist_triangle y (c.z s) (c.z t)]

#print axioms maskAround
#print axioms RimConvergence.chooseArc
end Rhombus
