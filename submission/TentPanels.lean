import DiamondTent

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

namespace Example

theorem sectorP : (sector A B P).Valid tent (insideFaces walls) := by
  have h (z : Point) (i : z∈(sector A B P).region) :
      |z.1|=z.1 ∧ |z.2|=z.2 ∧ |z.1|+|z.2|≤1 := by
    simp [Panel.region,insideFaces,sector,side,pairing,A,B] at i
    have u := abs_of_nonneg (show 0≤z.1 by linarith)
    have v := abs_of_nonneg (show 0≤z.2 by linarith)
    exact ⟨u,v,by rw [u,v];linarith⟩
  refine ⟨⟨⟨_,sectorWalk _ _ _⟩,?_,⟨(1/4,1/4),strictInside ?_⟩⟩,
    fun z i => (baseEq z).mpr (h z i).2.2,?_,?_⟩
  · norm_num [Prod.ext_iff,sector,insideFaces,side,pairing,A,B]
  · norm_num [sector,side,pairing,A,B]
  · simp [sector]
  intro z i
  obtain ⟨u,v,w⟩ := h z i
  rw [tent,max_eq_right (sub_nonneg.mpr w),u,v]
  simp only [sector,Plane.val,proj,P]
  ring


theorem sectorQ : (sector B C Q).Valid tent (insideFaces walls) := by
  have h (z : Point) (i : z∈(sector B C Q).region) :
      |z.1|=-z.1 ∧ |z.2|=z.2 ∧ |z.1|+|z.2|≤1 := by
    simp [Panel.region,insideFaces,sector,side,pairing,B,C] at i
    have u := abs_of_nonpos (show z.1≤0 by linarith)
    have v := abs_of_nonneg (show 0≤z.2 by linarith)
    exact ⟨u,v,by rw [u,v];linarith⟩
  refine ⟨⟨⟨_,sectorWalk _ _ _⟩,?_,⟨(-1/4,1/4),strictInside ?_⟩⟩,
    fun z i => (baseEq z).mpr (h z i).2.2,?_,?_⟩
  · norm_num [Prod.ext_iff,sector,insideFaces,side,pairing,B,C]
  · norm_num [sector,side,pairing,B,C]
  · simp [sector]
  intro z i
  obtain ⟨u,v,w⟩ := h z i
  rw [tent,max_eq_right (sub_nonneg.mpr w),u,v]
  simp only [sector,Plane.val,proj,Q]
  ring


theorem sectorR : (sector C D R).Valid tent (insideFaces walls) := by
  have h (z : Point) (i : z∈(sector C D R).region) :
      |z.1|=-z.1 ∧ |z.2|=-z.2 ∧ |z.1|+|z.2|≤1 := by
    simp [Panel.region,insideFaces,sector,side,pairing,C,D] at i
    have u := abs_of_nonpos (show z.1≤0 by linarith)
    have v := abs_of_nonpos (show z.2≤0 by linarith)
    exact ⟨u,v,by rw [u,v];linarith⟩
  refine ⟨⟨⟨_,sectorWalk _ _ _⟩,?_,⟨(-1/4,-1/4),strictInside ?_⟩⟩,
    fun z i => (baseEq z).mpr (h z i).2.2,?_,?_⟩
  · norm_num [Prod.ext_iff,sector,insideFaces,side,pairing,C,D]
  · norm_num [sector,side,pairing,C,D]
  · simp [sector]
  intro z i
  obtain ⟨u,v,w⟩ := h z i
  rw [tent,max_eq_right (sub_nonneg.mpr w),u,v]
  simp only [sector,Plane.val,proj,R]
  ring


theorem sectorS : (sector D A S).Valid tent (insideFaces walls) := by
  have h (z : Point) (i : z∈(sector D A S).region) :
      |z.1|=z.1 ∧ |z.2|=-z.2 ∧ |z.1|+|z.2|≤1 := by
    simp [Panel.region,insideFaces,sector,side,pairing,D,A] at i
    have u := abs_of_nonneg (show 0≤z.1 by linarith)
    have v := abs_of_nonpos (show z.2≤0 by linarith)
    exact ⟨u,v,by rw [u,v];linarith⟩
  refine ⟨⟨⟨_,sectorWalk _ _ _⟩,?_,⟨(1/4,-1/4),strictInside ?_⟩⟩,
    fun z i => (baseEq z).mpr (h z i).2.2,?_,?_⟩
  · norm_num [Prod.ext_iff,sector,insideFaces,side,pairing,D,A]
  · norm_num [sector,side,pairing,D,A]
  · simp [sector]
  intro z i
  obtain ⟨u,v,w⟩ := h z i
  rw [tent,max_eq_right (sub_nonneg.mpr w),u,v]
  simp only [sector,Plane.val,proj,S]
  ring

end Example

#print axioms Example.sectorP
#print axioms Example.sectorQ
#print axioms Example.sectorR
#print axioms Example.sectorS
end Rhombus
