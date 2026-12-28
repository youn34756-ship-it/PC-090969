import FluxBalance

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {v : Cap} {p : Panel} {e : Face} {fs : List Face} {x y z : Point} {f : Plane}


theorem Cap.line (v : Cap) (j : e∈v.rim) :
    Chain v.base v.u e.a e.b e.outerCost := by
  obtain ⟨d,i,h⟩ := v.polygon.vertices _ j
  obtain ⟨p,q⟩ := v.edgeSign j
  have b : 0<e.sqLen := positiveLength d
  let w := e.sqLen/(-e.flux)
  have m : 0<w := div_pos b (neg_pos.mpr p)
  have a : e.outerCost=work e.a e.b w := by
    rw [v.edgePrice j]
    change -e.flux=e.sqLen/(e.sqLen/(-e.flux))
    field_simp
  rw [a]
  apply Chain.edge i h m (fun z k => k _ j)
  intro z k
  have t := q z k
  unfold w
  rw [div_mul_eq_mul_div,←le_neg_iff_add_nonpos_left,div_le_iff₀ (neg_pos.mpr p)]
  linarith only [t]

theorem Walk.empty (h : Walk x [] y) : x=y := by cases h;rfl

theorem Cap.follow (v : Cap) (h : Walk x fs y)
    (i : ∀ e∈fs, e∈v.rim) (k : fs≠[]) :
    Chain v.base v.u x y (fs.map Face.outerCost).sum := by
  induction h with
  | nil => contradiction
  | @cons q l e g ih =>
    have b := v.line (i e List.mem_cons_self)
    rw [List.map_cons,List.sum_cons]
    by_cases r : l=[]
    · subst l
      rw [←g.empty]
      simpa using b
    exact b.join (ih (fun _ j => i _ (List.mem_cons_of_mem _ j)) r)

theorem Cap.closed (v : Cap) :
    ∃ x, Chain v.base v.u x x (v.rim.map Face.outerCost).sum := by
  have k : v.rim≠[] := by
    intro e
    have t : (3,0)∈insideFaces v.rim := by simp [e,insideFaces]
    have n := v.inside t
    norm_num [plate] at n
  obtain ⟨p,g⟩ := v.polygon.loop
  exact ⟨p,v.follow g (fun _ i => i) k⟩

theorem Cap.lower (v : Cap) : 10/optimum ≤ v.quotient := by
  obtain ⟨p,h⟩ := v.closed
  rw [quotient,v.costIdentity,div_le_div_iff₀ optimum_pos v.massPos]
  linarith only [h.compare v.admissible v.inside]

theorem capBounded : BddBelow (range Cap.quotient) := by
  refine ⟨10/optimum,?_⟩
  rintro _ ⟨v,rfl⟩
  exact v.lower

#print axioms Cap.line
#print axioms Walk.empty
#print axioms Cap.follow
#print axioms Cap.closed
#print axioms Cap.lower
#print axioms capBounded
end Rhombus
