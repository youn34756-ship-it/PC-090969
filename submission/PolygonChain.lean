import PolygonRim

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {a b : ℝ} {S : Set Point}

theorem PolygonRim.single (k : PolygonRim r) (i : r.z a ∈ S) (j : r.z b ∈ S)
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

theorem PolygonRim.toChain (k : PolygonRim r) (l : Run r a b)
    (v : S ⊆ range r.z) (u : ∀ t ∈ Icc a b, r.z t∈S) :
    Chain S r.u (r.z a) (r.z b) (r.d*swept a r.g b) := by
  induction l with
  | segment p _ _ g e =>
    exact k.single (u _ (left_mem_Icc.mpr p.le)) (u _ (right_mem_Icc.mpr p.le)) v p g e
  | join l j s t =>
    rw [l.add j l.gInt j.gInt,mul_add]
    exact (s (fun z i => u z ⟨i.1,i.2.trans j.lt.le⟩)).join
      (t (fun z i => u z ⟨l.lt.le.trans i.1,i.2⟩))

theorem PolygonRim.chain (k : PolygonRim r) (a : ℝ) :
    Chain (r.z '' Icc a (a+1/2)) r.u (r.z a) (r.z a) 1 := by
  have s := k.toChain (k.run a (a+1/2) (by linarith))
    (image_subset_range _ _) (fun t i => mem_image_of_mem _ i)
  rw [k.period a,k.full] at s
  exact s

#print axioms PolygonRim.single
#print axioms PolygonRim.toChain
#print axioms PolygonRim.chain
end Rhombus
