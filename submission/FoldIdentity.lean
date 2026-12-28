import PanelSupport

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {v : Cap} {p : Panel} {e : Face} {fs : List Face} {x y z : Point} {f : Plane}


def Face.sqLen (e : Face) := (e.b.1-e.a.1)^2+(e.b.2-e.a.2)^2
def Face.jumpFlux (e : Face) (g : Point) :=
  (e.b.2-e.a.2)*(e.f.grad.1-g.1)+(e.a.1-e.b.1)*(e.f.grad.2-g.2)

theorem Face.lenPos (h : e.a≠e.b) : 0<e.len := Real.sqrt_pos.mpr (positiveLength h)

theorem Face.unit (h : e.a≠e.b) : e.out.1^2+e.out.2^2=1 := by
  have u := Face.lenPos h
  have v : e.len^2=e.sqLen := Real.sq_sqrt (positiveLength h).le
  simp only [out,div_pow,←add_div,v]
  apply (div_eq_iff (show e.sqLen≠0 from (positiveLength h).ne')).mpr
  unfold sqLen
  ring

theorem Face.orthogonal (e : Face) :
    e.out.1*(e.b.1-e.a.1)+e.out.2*(e.b.2-e.a.2)=0 := by
  simp only [out];ring

theorem Face.absoluteFlux (h : e.a≠e.b) (g : Point) : e.jump g=|e.jumpFlux g| := by
  have v := Face.lenPos h
  rw [jump,←abs_of_pos v,←abs_mul]
  congr 1
  simp only [proj,out,Prod.fst_sub,Prod.snd_sub,jumpFlux]
  field_simp

theorem Face.linearJump (e : Face) (f : Plane)
    (i : e.f.val e.a=f.val e.a) (j : e.f.val e.b=f.val e.b) (z : Point) :
    e.sqLen*(e.f.val z-f.val z)=e.jumpFlux f.grad*side e.a e.b z := by
  unfold Plane.val proj at i j
  unfold Plane.val proj jumpFlux side pairing
  unfold sqLen
  linear_combination ((e.b.1-e.a.1)^2+(e.b.2-e.a.2)^2)*i + ((e.b.1-e.a.1)*(z.1-e.a.1)+(e.b.2-e.a.2)*(z.2-e.a.2))*(j-i)

theorem Face.rimLinear (i : e.f.val e.a=0) (j : e.f.val e.b=0) (z : Point) :
    e.sqLen*e.f.val z=e.flux*side e.a e.b z := by
  let f : Plane := ⟨0,0⟩
  have w (x) : f.val x=0 := by simp [Plane.val,f,proj]
  have h := e.linearJump f (i.trans (w _).symm) (j.trans (w _).symm) z
  simpa only [w,sub_zero,f,jumpFlux,Prod.fst_zero,Prod.snd_zero,flux] using h

#print axioms Face.lenPos
#print axioms Face.unit
#print axioms Face.orthogonal
#print axioms Face.absoluteFlux
#print axioms Face.linearJump
#print axioms Face.rimLinear
end Rhombus
