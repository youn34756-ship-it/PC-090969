import ArcCoordinates

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {a b s t : ℝ} {u : Point → ℝ} {S : Set Point} {D : ℝ}


theorem PreRim.step (k : PreRim r) (m : optimum/2<mass r.u)
    (i : s<a) (j : b<s+1/2) (d : Run r a b) :
    AngleStep (chartAt r s a) (chartAt r s b) := by
  induction d with
  | @join a b t q w v h =>
    exact (v i (w.lt.trans j)).trans (h (i.trans q.lt) j)
      (k.upper m i (q.lt.trans (w.lt.trans j))) (k.upper m (i.trans q.lt) (w.lt.trans j))
      (k.upper m ((i.trans q.lt).trans w.lt) j)
  | @segment a b p x y _ e =>
    constructor
    · apply sub_nonpos.mp
      rw [←k.chartSide,triangular,triangular]
      have h : side (r.z a) (r.z b) (r.z s) =
          r.d*(b-a)*pairing (r.X b) (r.Y b) (r.z b) (r.z s) := by
        rw [e];simp only [side,pairing];ring
      rw [h]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos k.speed (sub_pos.mpr p)).le (k.normals _ _)
    intro l u a₀
    let F := fun t => (b-t)*(chartAt r s a).1+(t-a)*(chartAt r s b).1
    have v : Continuous F := (continuous_const.sub continuous_id).mul continuous_const |>.add
      ((continuous_id.sub continuous_const).mul continuous_const)
    by_contra! b₀
    have h : 0∈Icc (F a) (F b) := by
      simp only [F,sub_self,zero_mul,zero_add,add_zero]
      exact ⟨(mul_neg_of_pos_of_neg (sub_pos.mpr p) a₀).le,mul_nonneg (sub_pos.mpr p).le b₀⟩
    obtain ⟨t,w,g⟩ := intermediate_value_Icc p.le v.continuousOn h
    have z := k.chartInterpolation x y w s p
    have f := congrArg Prod.fst z
    have n := congrArg Prod.snd z
    change (b-a)*(chartAt r s t).1=F t at f
    simp only [Prod.smul_snd,Prod.snd_add,smul_eq_mul,l,u,mul_zero,add_zero] at n
    have q := (sub_pos.mpr p).ne'
    exact (k.upper m (i.trans_le w.1) (w.2.trans_lt j)).2
      ((mul_eq_zero.mp n).resolve_left q) ((mul_eq_zero.mp (f.trans g)).resolve_left q)

theorem PreRim.ordered (k : PreRim r) (m : optimum/2<mass r.u)
    (i : s≤a) (j : a≤b) (w : b≤s+1/2) :
    side (r.z s) (r.z a) (r.z b) ≤ 0 := by
  rcases i.eq_or_lt with e|e
  · rw [e];simp [side,pairing]
  rcases j.eq_or_lt with q|q
  · rw [q];unfold side pairing;exact le_of_eq (by ring)
  rcases w.eq_or_lt with d|d
  · rw [d,k.period];simp [side,pairing]
  rw [k.chartSide]
  exact sub_nonpos.mpr (k.step m e d (k.run a b q)).turn

theorem PreRim.near (k : PreRim r) (m : optimum/2<mass r.u) : NearOptimal r :=
  ⟨⟨k.admissible,k.speed,k.unit,k.pos,k.run,k.period,k.px,k.py,k.pg,k.inside,k.zero,
    fun _ _ _ => k.ordered m,k.normals,k.support,k.normalize⟩,m.le⟩

#print axioms PreRim.step
#print axioms PreRim.ordered
#print axioms PreRim.near
end Rhombus
