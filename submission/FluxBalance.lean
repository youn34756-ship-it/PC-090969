import FluxSigns

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {v : Cap} {p : Panel} {e : Face} {fs : List Face} {x y z : Point} {f : Plane}


theorem Walk.telescope (h : Walk x fs y) (m : ∀ e∈fs, e.f=f) :
    (fs.map Face.flux).sum=(y.2-x.2)*f.grad.1+(x.1-y.1)*f.grad.2 := by
  induction h with
  | nil => simp
  | cons e _ ih =>
    rw [List.map_cons,List.sum_cons,ih (fun _ i => m _ (List.mem_cons_of_mem _ i))]
    rw [Face.flux,m e (List.mem_cons_self)]
    ring

theorem Cap.panelSum (v : Cap) (i : p∈v.cells) :
    (p.walls.map Face.flux).sum=0 := by
  have k := v.valid _ i
  obtain ⟨x,h⟩ := k.polygon.loop
  simpa using h.telescope k.same

theorem Cap.totalFlux (v : Cap) : (v.all.map Face.flux).sum=0 := by
  have a (l : List Panel) (i : ∀ p∈l, p∈v.cells) :
      ((l.flatMap Panel.walls).map Face.flux).sum=0 := by
    induction l with
    | nil => simp
    | cons p l h =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,
        v.panelSum (i _ List.mem_cons_self),h (fun _ j => i _ (List.mem_cons_of_mem _ j)),add_zero]
  exact a _ (fun _ i => i)

theorem Cap.innerSum (v : Cap) :
    ((v.folds.flatMap Hinge.sides).map Face.flux).sum=(v.folds.map Hinge.cost).sum := by
  have a (l : List Hinge) (i : ∀ p∈l, p∈v.folds) :
      ((l.flatMap Hinge.sides).map Face.flux).sum=(l.map Hinge.cost).sum := by
    induction l with
    | nil => simp
    | cons p l h =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,h (fun _ j => i _ (List.mem_cons_of_mem _ j)),
        List.map_cons,List.sum_cons,v.hingeSign (i p List.mem_cons_self)]
      simp [Hinge.sides]
  exact a _ (fun _ i => i)

theorem Cap.outerSum (v : Cap) :
    (v.rim.map Face.flux).sum= -(v.rim.map Face.outerCost).sum := by
  have a (l : List Face) (i : ∀ p∈l, p∈v.rim) :
      (l.map Face.flux).sum= -(l.map Face.outerCost).sum := by
    induction l with
    | nil => simp
    | cons p l h =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
        h (fun _ j => i _ (List.mem_cons_of_mem _ j)),v.edgePrice (i p List.mem_cons_self)]
      ring
  exact a _ (fun _ i => i)

theorem Cap.costIdentity (v : Cap) : v.variation=2*(v.rim.map Face.outerCost).sum := by
  have e := (v.incidence.map Face.flux).sum_eq
  rw [List.map_append,List.sum_append,v.innerSum,v.outerSum] at e
  have t := v.totalFlux
  unfold Cap.all at t
  unfold Cap.variation
  linarith only [e,t]

#print axioms Walk.telescope
#print axioms Cap.panelSum
#print axioms Cap.totalFlux
#print axioms Cap.innerSum
#print axioms Cap.outerSum
#print axioms Cap.costIdentity
end Rhombus
