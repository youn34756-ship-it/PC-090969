import PyramidTest

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

structure PreRim (r : TraceData) : Prop where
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
  normals : ∀ t s, pairing (r.X t) (r.Y t) (r.z t) (r.z s) ≤ 0
  support : ∀ t z, 0<r.u z → r.u z ≤ -r.g t*pairing (r.X t) (r.Y t) (r.z t) z
  normalize : r.d*swept 0 r.g (1/2)=1

variable {r : TraceData} {x h : ℝ}

theorem PreRim.full (k : PreRim r) (a : ℝ) :
    r.d*swept a r.g (a+1/2)=1 := by
  have q := k.pg.intervalIntegral_add_eq a 0
  rw [zero_add,intervalIntegral.integral_of_le (by linarith : a≤a+1/2),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)] at q
  unfold swept
  rw [q]
  exact k.normalize

variable {r : TraceData} {a b : ℝ} {S : Set Point}

theorem PreRim.single (k : PreRim r) (i : r.z a ∈ S) (j : r.z b ∈ S)
    (v : S ⊆ range r.z) (p : a<b) (g : FixedOn r.g a b)
    (l : r.z b = ((r.z a).1-r.d*(b-a)*r.Y b,(r.z a).2+r.d*(b-a)*r.X b)) :
    Chain S r.u (r.z a) (r.z b) (r.d*swept a r.g b) := by
  let L := r.d*(b-a)
  have hp : 0<L := mul_pos k.speed (sub_pos.mpr p)
  have q := k.pos b
  have t : r.d*swept a r.g b = work (r.z a) (r.z b) (L/r.g b) := by
    rw [g.eval p,work,l]
    rw [←mul_assoc]
    simp only [sub_sub_cancel_left,add_sub_cancel_left]
    field_simp
    rw [add_comm (r.Y b^2),k.unit]
    unfold L
    ring
  have e (z : Point) : side (r.z a) (r.z b) z =
      L*pairing (r.X b) (r.Y b) (r.z b) z := by
    rw [l]
    unfold side pairing L
    dsimp
    ring
  rw [t]
  apply Chain.edge i j (div_pos hp q)
  · intro z u
    obtain ⟨s,rfl⟩ := v u
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (k.normals _ _)
  intro z u
  rw [e]
  have m := k.support b z u
  field_simp
  nlinarith

theorem PreRim.toChain (k : PreRim r) (l : Run r a b)
    (v : S ⊆ range r.z) (u : ∀ t ∈ Icc a b, r.z t∈S) :
    Chain S r.u (r.z a) (r.z b) (r.d*swept a r.g b) := by
  induction l with
  | segment p _ _ g e =>
    exact k.single (u _ (left_mem_Icc.mpr p.le)) (u _ (right_mem_Icc.mpr p.le)) v p g e
  | join l j s t =>
    rw [l.add j l.gInt j.gInt,mul_add]
    exact (s (fun z i => u z ⟨i.1,i.2.trans j.lt.le⟩)).join
      (t (fun z i => u z ⟨l.lt.le.trans i.1,i.2⟩))


theorem PreRim.simple (k : PreRim r) (u : optimum/2<mass r.u)
    (p : a<b) (q : b<a+1/2) : r.z a≠r.z b := by
  intro e
  have i := k.run a b p
  have j := k.run b (a+1/2) q
  have z (t) : r.z t ∈ range r.z := mem_range_self _
  have m := k.toChain i (Subset.rfl) (fun _ _ => z _)
  have n := k.toChain j (Subset.rfl) (fun _ _ => z _)
  rw [k.period,e] at n
  rw [e] at m
  have v : range r.z ⊆ plate := by rintro _ ⟨x,rfl⟩;exact k.inside x
  have w := k.full a
  rw [i.add j i.gInt j.gInt,mul_add] at w
  linarith only [u,m.compare k.admissible v,n.compare k.admissible v,
    congrArg (fun x => optimum*x) w]

theorem PreRim.zero (k : PreRim r) (t : ℝ) : r.u (r.z t)=0 := by
  apply le_antisymm _ (k.admissible.pos _)
  by_contra! e
  have h := k.support t _ e
  simp [pairing] at h
  exact e.not_ge h

#print axioms PreRim.full
#print axioms PreRim.single
#print axioms PreRim.toChain
#print axioms PreRim.simple
#print axioms PreRim.zero
end Rhombus
