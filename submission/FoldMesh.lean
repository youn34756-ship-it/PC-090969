import ExtremalCurve

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

/-- An affine face of a cap, with the standard Cartesian gradient. -/
structure Plane where
  grad : Point
  bias : ℝ

def Plane.val (f : Plane) (z : Point) := proj f.grad.1 f.grad.2 z + f.bias

/-- Oriented cell side. Its cell lies on the left. -/
structure Face where
  a : Point
  b : Point
  f : Plane

structure Hinge where
  left : Face
  right : Plane

def Hinge.other (h : Hinge) : Face := ⟨h.left.b,h.left.a,h.right⟩
def Hinge.sides (h : Hinge) := [h.left,h.other]

inductive Walk : Point → List Face → Point → Prop
  | nil (a) : Walk a [] a
  | cons {q : Point} {fs : List Face} (e : Face) (tail : Walk e.b fs q) :
      Walk e.a (e::fs) q

def insideFaces (fs : List Face) : Set Point :=
  {z | ∀ e∈fs, side e.a e.b z≤0}

structure Polygon (fs : List Face) : Prop where
  loop : ∃ p, Walk p fs p
  vertices : ∀ e∈fs, e.a≠e.b ∧ e.a∈insideFaces fs ∧ e.b∈insideFaces fs
  full : (interior (insideFaces fs)).Nonempty

structure Panel where
  walls : List Face
  plane : Plane

def Panel.region (p : Panel) := insideFaces p.walls

structure Panel.Valid (p : Panel) (u : Point → ℝ) (P : Set Point) : Prop where
  polygon : Polygon p.walls
  within : p.region⊆P
  same : ∀ e∈p.walls, e.f=p.plane
  eq : EqOn u p.plane.val p.region

/-- Finite conforming polygonal partition, including the jump to zero along
    every outer side. Straight sides may be subdivided at partition nodes. -/
structure Cap where
  rim : List Face
  cells : List Panel
  folds : List Hinge
  u : Point → ℝ
  polygon : Polygon rim
  inside : insideFaces rim⊆plate
  valid : ∀ p∈cells, p.Valid u (insideFaces rim)
  cover : ∀ z∈insideFaces rim, ∃ p∈cells, z∈p.region
  disjoint : cells.Pairwise (fun p q => Disjoint (interior p.region) (interior q.region))
  incidence : (cells.flatMap Panel.walls).Perm (folds.flatMap Hinge.sides ++ rim)
  cont : Continuous u
  concave : ConcaveOn ℝ (insideFaces rim) u
  zero : ∀ z∈frontier (insideFaces rim), u z=0
  outside : ∀ z∉insideFaces rim, u z=0
  nonzero : ∃ z, u z≠0

def Cap.base (v : Cap) := insideFaces v.rim

def Face.len (e : Face) := Real.sqrt ((e.b.1-e.a.1)^2+(e.b.2-e.a.2)^2)
def Face.out (e : Face) : Point := ((e.b.2-e.a.2)/e.len,(e.a.1-e.b.1)/e.len)
def Face.flux (e : Face) := (e.b.2-e.a.2)*e.f.grad.1 + (e.a.1-e.b.1)*e.f.grad.2
def Face.jump (e : Face) (g : Point) :=
  e.len * |proj e.out.1 e.out.2 (e.f.grad-g)|
def Face.outerCost (e : Face) := e.jump 0
def Hinge.cost (h : Hinge) := h.left.jump h.right.grad

def Cap.variation (v : Cap) := (v.folds.map Hinge.cost).sum+(v.rim.map Face.outerCost).sum
def Cap.quotient (v : Cap) := 5*v.variation/mass v.u
def capValue := sInf (range Cap.quotient)

end Rhombus
