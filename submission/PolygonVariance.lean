import PolygonUniform

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

def squareControl (f : ℝ → ℝ) (x h K : ℝ) : Prop :=
  IntegrableOn (fluctuation f x h) (arc x h) ∧ (∫ t in arc x h, fluctuation f x h t)≤K

variable {r : TraceData}

theorem NearOptimal.allThree (k : NearOptimal r) (x : ℝ) {h : ℝ} (p : 0<h) (v : h≤1/4) :
    let K := uniformC*(h^3+(optimum-mass r.u))
    squareControl r.X x h K ∧ squareControl r.Y x h K ∧
    squareControl (fun t => Real.log (r.g t)) x h K := by
  have i := (k.arc (x:=x) p).toArcFrame
  have l := k.chord x p v
  obtain ⟨a,b⟩ := unitVariance p i.xi i.yi i.unit
  obtain ⟨c,d⟩ := unitVariance p i.yi i.xi
    (i.unit.mono fun t j => (add_comm _ _).trans j)
  have j := (k.run x (x+h) (by linarith)).int (fun _ _ g => Real.log g)
  obtain ⟨e,f⟩ := logarithmArc p i.gi i.bi j i.gp i.ap
  refine ⟨⟨a,b.trans (le_trans ?_ l)⟩,⟨c,d.trans (le_trans ?_ l)⟩,⟨e,f.trans (le_trans ?_ l)⟩⟩
  · apply mul_le_mul_of_nonneg_left _ p.le
    unfold defect
    linarith [i.amgm]
  · apply mul_le_mul_of_nonneg_left _ p.le
    unfold defect
    linarith [i.amgm]
  apply mul_le_mul_of_nonneg_left _ p.le
  unfold defect reciprocal
  linarith [i.unitMean]

structure Efficient (R : ℕ → TraceData) : Prop where
  good : ∀ j, NearOptimal (R j)
  limit : Tendsto (fun j => mass (R j).u) atTop (𝓝 optimum)

variable {R : ℕ → TraceData}

theorem Efficient.hypotheses (a : Efficient R) :
    RimHyp (fun j => (R j).X) ∧ RimHyp (fun j => (R j).Y) ∧
    RimHyp (fun j t => Real.log ((R j).g t)) := by
  let ξ := fun j => optimum-mass (R j).u
  have t : Tendsto ξ atTop (𝓝 0) := by simpa [ξ] using a.limit.const_sub optimum
  have v (j) := (a.good j).run 0 1 zero_lt_one
  have i (j) := (v j).int (fun x _ _ => x)
  have k (j) := (v j).int (fun _ y _ => y)
  have m (j) := (v j).int (fun _ _ g => Real.log g)
  refine ⟨⟨⟨1,uniformC,1/4,ξ,uniformC_pos,zero_le_one,by norm_num,t,i,
    fun j => normalTotal (i j) (fun z => ((a.good j).axes z).1),
    fun j x _ p q _ _ => ((a.good j).allThree x p q).1⟩,fun j s _ => (a.good j).px s⟩,
    ⟨⟨1,uniformC,1/4,ξ,uniformC_pos,zero_le_one,by norm_num,t,k,
    fun j => normalTotal (k j) (fun z => ((a.good j).axes z).2),
    fun j x _ p q _ _ => ((a.good j).allThree x p q).2.1⟩,fun j s _ => (a.good j).py s⟩,
    ⟨⟨logMass,uniformC,1/4,ξ,uniformC_pos,logMass_pos.le,by norm_num,t,m,
    fun j => (a.good j).logBound,
    fun j x _ p q _ _ => ((a.good j).allThree x p q).2.2⟩,
    fun j s _ => congrArg Real.log ((a.good j).pg s)⟩⟩

#print axioms NearOptimal.allThree
#print axioms Efficient.hypotheses
end Rhombus
