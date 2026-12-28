import ShiftPair

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

def boundaryPair (c : Curve) (v : Point) (ψ : Point → ℝ) :=
  ∫ s in Ico (0:ℝ) (1/2), density c v (ψ ∘ c.z) s

theorem RimConvergence.relaxedBound (l : RimConvergence R φ c) (k : SmoothField ψ)
    (p : ∀ x, 0≤ψ x) (v : Point) {ε : ℝ} (a : 0<ε) :
    (∫ x, envelope c c.g x*dir (dir ψ v) v x)-ε*mass (envelope c c.g) ≤
      boundaryPair c v ψ+ε*boundaryPair c v (fun _ => 1) := by
  let u := envelope c c.g
  let g := dir (dir ψ v) v
  have m : SmoothField g := (k.dirField _).dirField _
  obtain ⟨r,b,d⟩ := m.smallShift v a
  obtain ⟨s,n,f⟩ := k.smallShift v a
  let h := min r s
  have q : 0<h := lt_min b n
  obtain ⟨w,j,e⟩ := k.exchangeStep l.cap.cont v h
  have o : Integrable (fun x => u x*g x) := by simpa using m.productInt l.cap.cont 0
  have i := l.cap.int.const_mul ε
  have y : (∫ x, u x*g x)-ε*mass u ≤ (∫ x, u x*stepTwo ψ v h x)/h^2 := by
    rw [mass,←integral_const_mul,←integral_sub o i,←integral_div]
    apply integral_mono (o.sub i) (w.div_const _)
    intro x
    obtain ⟨t,z,eq⟩ := k.stepValue q x v
    have l1 := (abs_lt.mp (d x t (z.trans (min_le_left _ _)))).1
    change u x*g x-ε*u x≤u x*stepTwo ψ v h x/h^2
    rw [eq,show u x*(h^2*dir (dir ψ v) v (x+t • v))/h^2=u x*g (x+t • v) by
      field_simp;rfl]
    have l2 : g x-ε≤g (x+t • v) := by linarith
    linarith only [mul_le_mul_of_nonneg_left l2 (show 0≤u x from envPos _ _ _)]
  apply y.trans
  rw [e]
  apply (div_le_iff₀ (sq_pos_of_pos q)).mpr
  have z : Integrable (fun x => gapAt c v h x*ψ x) :=
    ((l.gapCont v h).mul k.diff.continuous).integrable_of_hasCompactSupport k.compact.mul_left
  apply (integral_mono j z (fun x => mul_le_mul_of_nonneg_right (le_max_right _ _) (p x))).trans
  have r1 := k.diff.continuous.comp l.cont
  have r2 : Continuous (fun s => (ψ ∘ c.z) s+ε) := r1.add continuous_const
  apply (l.exitEstimate q k.diff.continuous k.compact p r2 (v:=v)
    (fun s t z => by
      have l1 := (abs_lt.mp (f (c.z s) t (z.trans (min_le_right _ _)))).2
      dsimp only [Function.comp_apply]
      linarith)).trans_eq
  congr 1
  unfold boundaryPair
  rw [←integral_const_mul,←integral_add (l.densityInt v r1)
    ((l.densityInt v (F:=(fun _ => 1) ∘ c.z) (continuous_const.comp l.cont)).const_mul ε)]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t _
  simp only [density,Function.comp_apply]
  ring

theorem RimConvergence.weakBound (l : RimConvergence R φ c) (k : SmoothField ψ)
    (p : ∀ x, 0≤ψ x) (v : Point) :
    (∫ x, envelope c c.g x*dir (dir ψ v) v x) ≤ boundaryPair c v ψ := by
  apply le_of_tendsto_of_tendsto
    (f:=fun ε : ℝ => (∫ x, envelope c c.g x*dir (dir ψ v) v x)-ε*mass (envelope c c.g))
    (g:=fun ε : ℝ => boundaryPair c v ψ+ε*boundaryPair c v (fun _ => 1)) (b:=𝓝[>] 0)
  · simpa using (tendsto_const_nhds (x:=(∫ x, envelope c c.g x*dir (dir ψ v) v x))).sub
      ((nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) |> tendsto_id.mono_left |>.mul_const (mass (envelope c c.g)))
  · simpa using (tendsto_const_nhds (x:=boundaryPair c v ψ)).add
      ((nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) |> tendsto_id.mono_left |>.mul_const (boundaryPair c v (fun _ => 1)))
  exact (eventually_mem_nhdsWithin.mono (fun _ i => l.relaxedBound k p v i))

#print axioms RimConvergence.relaxedBound
#print axioms RimConvergence.weakBound
end Rhombus
