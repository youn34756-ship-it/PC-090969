import Stitch

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {r : TraceData} {a b s t : ℝ} {u : Point → ℝ} {S : Set Point} {D : ℝ}

variable {p q z : Point} {d E c L M α : ℝ} {v : TraceData}


def lineTrace (p q : Point) (L d a w : ℝ) : TraceData where
  z t := p + (d*(t-a)/L) • (q-p)
  X _ := (q.2-p.2)/L
  Y _ := (p.1-q.1)/L
  g _ := L/w
  d := d
  u _ := 0

variable {w : ℝ}

theorem lineSide (p q : Point) (d a w t : ℝ) (h : 0<L) (z : Point) :
    let v := lineTrace p q L d a w
    L*pairing (v.X t) (v.Y t) (v.z t) z = side p q z := by
  simp only [lineTrace,pairing,side,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  field_simp
  ring

theorem lineRun (p q : Point) (d a w : ℝ) (h : 0<L) (i : s<t) :
    Run (lineTrace p q L d a w) s t := by
  refine Run.segment i (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  apply Prod.ext <;>
    simp only [lineTrace,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> field_simp <;> ring

theorem lineMark (y : 0<w) (h : 0<L)
    (k : L^2=(p.1-q.1)^2+(q.2-p.2)^2) (v : ∀ z∈S, side p q z≤0)
    (f : ∀ z, 0<u z → side p q z+w*u z≤0) (d a t : ℝ) :
    marked (lineTrace p q L d a w) S u t := by
  let r := lineTrace p q L d a w
  refine ⟨?_,div_pos h y,?_,?_⟩
  · simp only [lineTrace,div_pow,←add_div,add_comm ((q.2-p.2)^2),←k]
    exact div_self (by positivity)
  · intro z i
    apply nonpos_of_mul_nonpos_right _ h
    rw [lineSide p q d a w t h z]
    exact v z i
  intro z i
  change u z ≤ -(L/w)*pairing (r.X t) (r.Y t) (r.z t) z
  rw [←neg_div,div_mul_eq_mul_div,le_div_iff₀ y,neg_mul]
  have g : L*pairing (r.X t) (r.Y t) (r.z t) z = side p q z := lineSide _ _ _ _ _ _ h _
  linarith only [f z i,g]

#print axioms lineSide
#print axioms lineRun
#print axioms lineMark
end Rhombus
