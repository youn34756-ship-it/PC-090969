import ChainLength

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {a b s t : ℝ} {u : Point → ℝ} {S : Set Point} {D : ℝ}

variable {p q z : Point} {d E c L M α : ℝ} {v : TraceData}


structure Cycle (r : TraceData) : Prop where
  z : Function.Periodic r.z (1/2)
  x : Function.Periodic r.X (1/2)
  y : Function.Periodic r.Y (1/2)
  g : Function.Periodic r.g (1/2)
  run : ∀ a∈Once, ∀ b∈Once, a<b → Run r a b

theorem shiftFixed {f : ℝ → ℝ} (h : FixedOn f a b) (p : Function.Periodic f t) :
    FixedOn f (a+t) (b+t) := by
  intro s i
  have v := p (s-t)
  rw [sub_add_cancel] at v
  exact v.trans ((h _ ⟨by linarith [i.1],by linarith [i.2]⟩).trans (p b).symm)

theorem Cycle.shift (k : Cycle r) (i : Run r a b) (n : ℤ) :
    Run r (a+n • (1/2:ℝ)) (b+n • (1/2:ℝ)) := by
  induction i with
  | segment p x y g e =>
    refine Run.segment (by linarith) (shiftFixed x (k.x.zsmul _))
      (shiftFixed y (k.y.zsmul _)) (shiftFixed g (k.g.zsmul _)) ?_
    rw [k.z.zsmul,k.z.zsmul,k.x.zsmul,k.y.zsmul,add_sub_add_right_eq_sub]
    exact e
  | join _ _ l m => exact l.join m

theorem Cycle.doubleRun (k : Cycle r) (i : a∈Once) (j : a<b) (h : b≤1) :
    Run r a b := by
  have v (s : ℝ) (u : 1/2≤s) (w : s<b) : Run r s b := by
    have t := k.run (s-1/2) ⟨by linarith,by linarith⟩ (b-1/2) ⟨by linarith,by linarith⟩
      (by linarith)
    simpa using k.shift t (1:ℤ)
  rcases le_or_gt b (1/2) with e|e
  · exact k.run a i b ⟨i.1.trans j.le,e⟩ j
  rcases i.2.eq_or_lt with y|y
  · exact v a y.ge j
  exact (k.run a i _ (right_mem_Icc.mpr (by norm_num)) y).join (v _ le_rfl e)

theorem Cycle.shortRun (k : Cycle r) (p : a<b) (u : b≤a+1/2) : Run r a b := by
  have i : (0:ℝ)<1/2 := by norm_num
  let n := toIocDiv i 0 a
  let t := toIocMod i 0 a
  have e : t+n • (1/2:ℝ)=a := toIocMod_add_toIocDiv_zsmul i 0 a
  have h : t∈Once := by
    apply Ioc_subset_Icc_self
    simpa [t] using toIocMod_mem_Ioc i 0 a
  have m := k.doubleRun h (show t<b-n • (1/2:ℝ) by linarith) (by linarith [h.2])
  have y := k.shift m n
  rwa [e,sub_add_cancel] at y

theorem Cycle.fullRun (k : Cycle r) (p : a<b) : Run r a b := by
  obtain ⟨n,t⟩ := exists_nat_gt (2*(b-a))
  induction n generalizing b with
  | zero => norm_num at t;linarith
  | succ n ih =>
    push_cast at t
    rcases le_or_gt b (a+1/2) with h|h
    · exact k.shortRun p h
    exact (ih (show a<b-1/2 by linarith) (by linarith)).join
      (k.shortRun (by linarith) (by linarith))

#print axioms shiftFixed
#print axioms Cycle.shift
#print axioms Cycle.doubleRun
#print axioms Cycle.shortRun
#print axioms Cycle.fullRun
end Rhombus
