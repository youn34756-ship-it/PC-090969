import RepeatPiece

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {a b s t : ℝ} {u : Point → ℝ} {S : Set Point} {D : ℝ}

variable {p q z : Point} {d E c L M α : ℝ} {v : TraceData}


theorem Piece.toPreRim (h : Piece r S u d 0 (1/2) p p 1) (v : 0<d)
    (f : PlateFunction u) (i : S⊆plate) : PreRim (repeatTrace r u) := by
  have x (t : ℝ) := h.mark _ (wrapMem t)
  have j (t : ℝ) := h.bound _ (Ioc_subset_Icc_self (wrapMem t))
  have k := h.cycle
  refine ⟨f,v.trans_eq h.rate.symm,fun t => (x t).1,fun t => (x t).2.1,
    fun _ _ e => k.fullRun e,k.z,k.x,k.y,k.g,
    fun t => convexHull_min i plateConvex (j t),fun t s =>
      hullPlane (x t).2.2.1 _ (j s),fun t => (x t).2.2.2,?_⟩
  rw [(h.transfer h.repeatFit).rate]
  exact (h.transfer h.repeatFit).price

theorem PlateFunction.scaleBy (f : PlateFunction u) (p : 0<α) :
    PlateFunction (fun z => α*u z) :=
  ⟨continuous_const.mul f.cont,fun z => mul_nonneg p.le (f.pos z),
    fun z i => f.bound z (pos_of_mul_pos_right i p.le)⟩

theorem highTrace (i : a∈achievable) (p : optimum/2<a) :
    ∃ r, NearOptimal r ∧ mass r.u=a := by
  rcases i with rfl|⟨u,S,x,D,f,m,k,v,rfl⟩
  · exact (not_lt.mpr (half_pos optimum_pos).le p).elim
  let g := fun z => D⁻¹*u z
  have e : mass g=mass u/D := by
    unfold mass g
    rw [integral_const_mul,div_eq_inv_mul]
  have h : ∃ z, 0<g z := by
    by_contra! d
    have t : mass g≤0 := integral_nonpos d
    linarith [optimum_pos]
  obtain ⟨z,j⟩ := h
  have b : Chain S g x x 1 := by
    have r := k.rescale (inv_pos.mpr v)
    rw [inv_mul_cancel₀ v.ne'] at r
    exact r
  obtain ⟨L,q,w⟩ := b.realize j
  obtain ⟨r,o⟩ := w (2*L) (by positivity) 0 (1/2) (by ring)
  have n := o.toPreRim (by positivity) (f.scaleBy (inv_pos.mpr v)) m
  exact ⟨_,n.near (p.trans_eq e.symm),e⟩

#print axioms Piece.toPreRim
#print axioms PlateFunction.scaleBy
#print axioms highTrace
end Rhombus
