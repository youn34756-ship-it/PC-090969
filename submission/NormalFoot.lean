import InnerDistance

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


variable {z : Point}

def outward (c : Curve) (z : Point) (t r : ℝ) : Point :=
  (z.1+r*c.X t,z.2+r*c.Y t)

theorem outwardPair (c : Curve) (z : Point) (s t r : ℝ) :
    pairing (c.X s) (c.Y s) (c.z s) (outward c z t r) =
    -depthPlane c z s+r*normalDot c s t := by
  simp only [pairing,outward,normalDot,depthPlane];ring

theorem RimConvergence.foot (l : RimConvergence R φ c) (m : z∈body c)
    (i : t∈Twice) (e : depth c z=depthPlane c z t) :
    ∃ s∈Ico (0:ℝ) (1/2), z=inward c s (depth c z) := by
  let w := outward c z t (depth c z)
  obtain ⟨_,_,_,p⟩ := l.depthMin z
  have k : w∈body c := by
    intro r j
    rw [show w=outward c z t (depth c z) from rfl,outwardPair]
    have a := mul_le_mul_of_nonneg_left (l.dotBounds j i).2 (l.depthNonneg m)
    linarith [p r j]
  have b : pairing (c.X t) (c.Y t) (c.z t) w=0 := by
    unfold w
    rw [outwardPair,e,normalDot,←sq,←sq,l.unit _ i];ring
  obtain ⟨r,u,d⟩ := l.covers k i b
  obtain ⟨s,j,x⟩ := l.zeroRim k (by rw [←d];exact envZero _ _ u)
  have a := oneTurn (Ico_subset_Icc_self j)
  obtain ⟨h,f⟩ := l.sameNormal i a (by unfold contact;rw [x];exact b)
  refine ⟨s,j,?_⟩
  rw [inward,x]
  simp [w,outward,h,f]

theorem RimConvergence.normalForm (l : RimConvergence R φ c) (m : z∈body c) :
    ∃ s∈Ico (0:ℝ) (1/2), z=inward c s (depth c z) := by
  obtain ⟨t,i,e,_⟩ := l.depthMin z
  exact l.foot m i e

theorem RimConvergence.normalLength (l : RimConvergence R φ c) (i : t∈Twice)
    (r : ℝ) : squareDist (c.z t) (inward c t r)=r^2 := by
  simp only [squareDist,inward]
  linear_combination r^2*(l.unit t i)

theorem RimConvergence.minDistance (l : RimConvergence R φ c) (m : z∈body c) :
    IsLeast ((fun p => squareDist p z) '' frontier (body c)) (depth c z^2) := by
  rw [l.rimEq]
  obtain ⟨s,j,x⟩ := l.normalForm m
  refine ⟨⟨_,mem_image_of_mem _ j,?_⟩,?_⟩
  · change squareDist (c.z s) z=_
    rw [x,l.normalLength (oneTurn (Ico_subset_Icc_self j)),←x]
  rintro _ ⟨_,⟨t,i,rfl⟩,rfl⟩
  exact l.depthLower m (oneTurn (Ico_subset_Icc_self i))

#print axioms outwardPair
#print axioms RimConvergence.foot
#print axioms RimConvergence.normalForm
#print axioms RimConvergence.normalLength
#print axioms RimConvergence.minDistance
end Rhombus
