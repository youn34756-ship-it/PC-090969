import PolygonVariance

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

abbrev Twice := Icc (0:ℝ) 1
abbrev Once := Icc (0:ℝ) (1/2)

structure Curve where
  X : ℝ → ℝ
  Y : ℝ → ℝ
  logG : ℝ → ℝ
  o : Point
  d : ℝ

def Curve.z (c : Curve) (t : ℝ) : Point :=
  (c.o.1-c.d*primitive c.Y t,c.o.2+c.d*primitive c.X t)

def Curve.g (c : Curve) (t : ℝ) := Real.exp (c.logG t)

structure RimConvergence (R : ℕ → TraceData) (φ : ℕ → ℕ) (c : Curve) : Prop where
  seq : Efficient R
  strict : StrictMono φ
  rx : RimField (fun j => (R j).X) φ c.X
  ry : RimField (fun j => (R j).Y) φ c.Y
  lr : RimField (fun j t => Real.log ((R j).g t)) φ c.logG
  start : Tendsto (fun j => (R (φ j)).z 0) atTop (𝓝 c.o)
  speed : Tendsto (fun j => (R (φ j)).d) atTop (𝓝 c.d)

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve}

theorem Efficient.extract (k : Efficient R) : ∃ φ c, RimConvergence R φ c := by
  obtain ⟨u,v,w⟩ := k.hypotheses
  obtain ⟨ψ,a,b,e,s,x,y,g,_,_⟩ := rimCompactness u v (G:=fun j => (R j).g) w
    (fun j => Eventually.of_forall (k.good j).unit) (fun j => Eventually.of_forall (k.good j).pos)
  let S := slabBox ×ˢ Icc speedBase speedTop
  let h := fun j => ((R (ψ j)).z 0,(R (ψ j)).d)
  have i (j) : h j ∈ S :=
    ⟨plateBox ((k.good _).inside 0),(k.good _).speedMin,(k.good _).speedMax⟩
  obtain ⟨⟨o,d⟩,_,ρ,r,t⟩ := (boxCompact.prod isCompact_Icc).tendsto_subseq i
  rw [nhds_prod_eq] at t
  exact ⟨ψ ∘ ρ,⟨a,b,e,o,d⟩,k,s.comp r,x.select r,y.select r,g.select r,t.fst,t.snd⟩

theorem RimConvergence.speedGood (l : RimConvergence R φ c) : 0<c.d :=
  speedBase_pos.trans_le (ge_of_tendsto l.speed
    (Eventually.of_forall fun j => (l.seq.good (φ j)).speedMin))

theorem RimConvergence.unit (l : RimConvergence R φ c) :
    ∀ t∈Twice, c.X t^2+c.Y t^2=1 :=
  unitNormal l.rx l.ry (fun j => Eventually.of_forall (l.seq.good j).unit)

theorem RimConvergence.fields (l : RimConvergence R φ c) :
    ∀ᵐ t ∂volume.restrict Twice,
      Tendsto (fun j => (R (φ j)).X t) atTop (𝓝 (c.X t)) ∧
      Tendsto (fun j => (R (φ j)).Y t) atTop (𝓝 (c.Y t)) ∧
      Tendsto (fun j => (R (φ j)).g t) atTop (𝓝 (c.g t)) := by
  rw [show Twice=Icc (0:ℝ) 1 from rfl,←Measure.restrict_congr_set Ioc_ae_eq_Icc]
  filter_upwards [l.rx.1.2.2.2,l.ry.1.2.2.2,l.lr.1.2.2.2] with t x y v
  exact ⟨x,y,(Real.continuous_exp.continuousAt.tendsto.comp v).congr'
    (Eventually.of_forall fun n => Real.exp_log ((l.seq.good (φ n)).pos t))⟩

#print axioms Efficient.extract
#print axioms RimConvergence.speedGood
#print axioms RimConvergence.unit
#print axioms RimConvergence.fields
end Rhombus
