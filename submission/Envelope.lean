import Enclosure

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

def face (c : Curve) (g : ℝ → ℝ) (z : Point) (t : ℝ) :=
  max 0 (-g t * pairing (c.X t) (c.Y t) (c.z t) z)

def envelope (c : Curve) (g : ℝ → ℝ) (z : Point) := sInf (face c g z '' Twice)

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {z : Point} {g : ℝ → ℝ}

theorem toEnvelope {a : ℝ} (p : ∀ t∈Twice, a ≤ face c g z t) : a≤envelope c g z := by
  apply le_csInf ⟨_,mem_image_of_mem _ RingEnd⟩
  rintro _ ⟨t,u,rfl⟩
  exact p t u

theorem fromEnvelope (c : Curve) (g : ℝ → ℝ) (z : Point) {t : ℝ} (p : t∈Twice) :
    envelope c g z ≤ face c g z t := by
  refine csInf_le ⟨0,?_⟩ (mem_image_of_mem _ p)
  rintro _ ⟨s,_,rfl⟩
  exact le_max_left _ _

theorem envPos (c : Curve) (g : ℝ → ℝ) (z : Point) : 0≤envelope c g z :=
  toEnvelope fun _ _ => le_max_left _ _

theorem envStrict (p : 0<envelope c g z) (v : ∀ t∈Twice, 0<g t) :
    strictlyInside c z := by
  intro t h
  have j := (lt_max_iff.mp (p.trans_le (fromEnvelope c g z h))).resolve_left (lt_irrefl _)
  exact neg_of_mul_pos_right j (neg_nonpos.mpr (v t h).le)

theorem envSupports (p : 0<envelope c g z) {t : ℝ} (h : t∈Twice) :
    envelope c g z ≤ -g t * pairing (c.X t) (c.Y t) (c.z t) z :=
  (le_max_iff.mp (fromEnvelope c g z h)).resolve_left (not_le.mpr p)

theorem RimConvergence.faceCont (l : RimConvergence R φ c) (k : Continuous g) (z : Point) :
    Continuous (face c g z) := by
  have f := l.rx.2.1.choose_spec.continuous
  have j := l.ry.2.1.choose_spec.continuous
  exact continuous_const.max (k.neg.mul ((f.mul (continuous_const.sub l.cont.fst)).add
    (j.mul (continuous_const.sub l.cont.snd))))

theorem RimConvergence.attain (l : RimConvergence R φ c) (k : Continuous g) (z : Point) :
    ∃ t∈Twice, envelope c g z=face c g z t := by
  obtain ⟨t,h,e⟩ := isCompact_Icc.exists_isMinOn ⟨_,RingEnd⟩ (l.faceCont k z).continuousOn
  exact ⟨t,h,le_antisymm (fromEnvelope _ _ _ h) (toEnvelope fun _ p => e p)⟩

theorem envZero (c : Curve) (g : ℝ → ℝ) {t : ℝ} (h : t∈Twice) :
    envelope c g (c.z t)=0 := by
  apply le_antisymm _ (envPos _ _ _)
  exact (fromEnvelope c g _ h).trans (by simp [face,pairing])

#print axioms toEnvelope
#print axioms fromEnvelope
#print axioms envPos
#print axioms envStrict
#print axioms envSupports
#print axioms RimConvergence.faceCont
#print axioms RimConvergence.attain
#print axioms envZero
end Rhombus
