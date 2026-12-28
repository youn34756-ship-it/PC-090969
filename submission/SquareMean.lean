import LocalSlack

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}

variable {x y v z : Point} {h : ℝ}
variable {ψ : Point → ℝ} {F : ℝ → ℝ}

variable {u : Point → ℝ}
open scoped ContDiff
local instance : Measure.IsAddHaarMeasure (volume : Measure Point) :=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
variable {χ f : Point → ℝ} {w b : Point} {A B : Form}

variable {P Q : Point → Form} {ρ : Point → ℝ}

variable {m : Mask} {j : ℕ}
variable {C : ℝ}

def window1 (s h : ℝ) := Icc (s-h) (s+h)
def sqBox (x : Point) (h : ℝ) := window1 x.1 h ×ˢ window1 x.2 h

theorem sqBoxMem : y∈sqBox x h ↔ dist y x≤h := by
  simp only [sqBox,mem_prod,window1,mem_Icc,Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le]
  constructor <;> intro j <;> rcases j with ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem sqBoxCompact (x : Point) (h : ℝ) : IsCompact (sqBox x h) :=
  isCompact_Icc.prod isCompact_Icc

theorem sqBoxArea (x : Point) (a : 0≤h) : volume.real (sqBox x h)=4*h^2 := by
  change ((volume : Measure ℝ).prod volume).real _=_
  simp only [sqBox,window1,Measure.real,Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc,
    ENNReal.toReal_ofReal (show x.1+h-(x.1-h)≥0 by linarith),
    ENNReal.toReal_ofReal (show x.2+h-(x.2-h)≥0 by linarith)]
  ring

theorem alongAxis (e : h≠0) (f : ℝ → ℝ) :
    (∫ t in Twice, f (t*h))=h⁻¹*(∫ t in (0:ℝ)..h, f t) := by
  unfold Twice
  rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right f e]
  simp

theorem sweepAxis (a : 0<h) (i : Continuous u) (x v : Point) :
    2*h*sweep (h • v) u x=∫ t in -h..h, u (x+t • v) := by
  let f := fun t : ℝ => u (x+t • v)
  have k : Continuous f := by unfold f;fun_prop
  rw [sweep,←neg_smul]
  simp only [along,smul_smul]
  change 2*h*(((∫ t in Twice, f (t*h))+(∫ t in Twice, f (t*(-h))))/2)=∫ t in -h..h, f t
  rw [alongAxis a.ne',alongAxis (neg_ne_zero.mpr a.ne'),intervalIntegral.integral_symm (a:=-h) (b:=0),
    ←intervalIntegral.integral_add_adjacent_intervals (k.intervalIntegrable (-h) 0)
      (k.intervalIntegrable 0 h)]
  field_simp;ring

#print axioms sqBoxMem
#print axioms sqBoxCompact
#print axioms sqBoxArea
#print axioms alongAxis
#print axioms sweepAxis
end Rhombus
