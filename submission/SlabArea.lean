import PlateStrips

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {S : Set Point} {a b r : ℝ} {o : Point}

theorem shearSmall (p : |a|≤|b|) (u : b≠0) (h : 0≤r)
    {z : Point} (v : |pairing a b o z|≤(|a|+|b|)*r/2) :
    |a*(z.1-o.1)/b-o.2+z.2|≤r := by
  rw [show a*(z.1-o.1)/b-o.2+z.2 = pairing a b o z / b by unfold pairing;field_simp;ring,
    abs_div,div_le_iff₀ (abs_pos.mpr u)]
  nlinarith

theorem slabArea (p : 0 < |a|+|b|) (h : 0≤r) (j : S ⊆ plate)
    (v : ∀ z ∈ S, |pairing a b o z|≤(|a|+|b|)*r/2) :
    volume.real S ≤ 8*r := by
  rcases le_total |a| |b| with k|k
  · have t : b≠0 := abs_pos.mp (by linarith)
    exact stripBound h _ (shear a b o) (fun _ s => abs_le.mpr (plateBox (j s)).1)
      (fun _ s => shearSmall k t h (v _ s))
  have t : a≠0 := abs_pos.mp (by linarith)
  have d : MeasurePreserving (Prod.swap : Point → Point) :=
    Measure.measurePreserving_swap (μ:=volume) (ν:=volume)
  refine stripBound h _ ((shear b a o.swap).comp d)
    (fun _ s => abs_le.mpr (plateBox (j s)).2) ?_
  intro z s
  apply shearSmall (z:=z.swap) (o:=o.swap) k t h
  simpa only [pairing,Prod.fst_swap,Prod.snd_swap,add_comm] using v z s

theorem pairCont (a b : ℝ) (o : Point) : Continuous (pairing a b o) := by
  unfold pairing;fun_prop

theorem pairInt (a b : ℝ) (o : Point) (j : S ⊆ plate) :
    IntegrableOn (fun z => |pairing a b o z|) S :=
  ((pairCont a b o).abs.continuousOn.integrableOn_compact boxCompact).mono_set (j.trans plateBox)

#print axioms shearSmall
#print axioms slabArea
#print axioms pairCont
#print axioms pairInt
end Rhombus
