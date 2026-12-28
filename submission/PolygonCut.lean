import PolygonChain

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {x h : ℝ}

theorem PolygonRim.subset (k : PolygonRim r) (S : Set ℝ) : r.z '' S ⊆ plate := by
  rintro _ ⟨t,_,rfl⟩
  exact k.inside t

theorem PolygonRim.upper (k : PolygonRim r) : mass r.u≤optimum := by
  simpa only [mul_one] using (k.chain 0).compare k.admissible (k.subset _)

theorem PolygonRim.retains (k : PolygonRim r) (p : 0<h) (q : h<1/2) :
    retained x h r.d r.X r.Y r.g (r.z x) r.u := by
  let I := Icc (x+h) (x+1/2)
  have l := k.run x (x+h) (by linarith)
  have j := k.run (x+h) (x+1/2) (by linarith)
  have e : endPoint x h r.d r.X r.Y (r.z x)=r.z (x+h) := l.position.symm
  have a : r.d*swept (x+h) r.g (x+1/2) = 1-r.d*h*arcMean r.g x h := by
    have t := k.full x
    rw [l.add j l.gInt j.gInt,show swept x r.g (x+h)=h*arcMean r.g x h from arcIntegral p _ _] at t
    linarith
  refine ⟨r.z '' I,k.subset _,?_,?_⟩
  · rintro _ ⟨t,u,rfl⟩
    rw [e]
    exact k.order _ _ _ (by linarith) u.1 u.2
  have t := k.toChain j (image_subset_range r.z I) (fun _ i => mem_image_of_mem _ i)
  rw [k.period x,a] at t
  rwa [e]

theorem PolygonRim.estimate (k : PolygonRim r) (p : 0<h) (q : h<1/2)
    {m M B : ℝ} (v : 0<m) (l : m≤r.d) (j : r.d≤M)
    (b : arcMean (reciprocal r.g) x h≤B) :
    h*defect x h r.X r.Y r.g ≤ oscConstant m M B*(h^3+(optimum-mass r.u)) :=
  (k.arc p).oscillation k.admissible (k.retains p q) v l j b k.upper

#print axioms PolygonRim.subset
#print axioms PolygonRim.upper
#print axioms PolygonRim.retains
#print axioms PolygonRim.estimate
end Rhombus
