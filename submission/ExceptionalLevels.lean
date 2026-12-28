import CollarMap

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Rhombus

variable {R : ℕ → TraceData} {φ : ℕ → ℕ} {c : Curve} {s t : ℝ} {g : ℝ → ℝ}


theorem plateauLevels {S : Set ℝ} (k : Continuous g) (f : S.Finite)
    (h : ∀ t∈Ioo (0:ℝ) 1, g t∉S → ∀ᶠ r in 𝓝 t, g r=g t) :
    (g '' Twice).Finite := by
  apply ((f.insert (g 0)).insert (g 1)).subset
  rintro y ⟨t,j,e⟩
  by_contra! n
  simp only [mem_insert_iff,not_or] at n
  have m : IsCompact (Twice ∩ {x | g x=y}) := isCompact_Icc.inter_right
    (isClosed_eq k continuous_const)
  obtain ⟨a,⟨i,p⟩,u⟩ := m.exists_isLeast ⟨t,j,e⟩
  change g a=y at p
  have d := i.1.lt_of_ne (fun z => n.2.1 (p.symm.trans (congrArg _ z.symm)))
  have b := i.2.lt_of_ne (fun z => n.1 (p.symm.trans (congrArg _ z)))
  have v := h a ⟨d,b⟩ (by rw [p]; exact n.2.2)
  obtain ⟨l,r,w,z⟩ := mem_nhds_iff_exists_Ioo_subset.mp v
  obtain ⟨x,o,q⟩ := exists_between (max_lt d w.1)
  have x₀ : x∈Twice := ⟨((le_max_left _ _).trans o.le),q.le.trans i.2⟩
  have j₀ : g x=g a := z ⟨(le_max_right _ _).trans_lt o,q.trans w.2⟩
  exact q.not_ge (u (show x∈Twice ∩ {x | g x=y} from ⟨x₀,j₀.trans p⟩))

theorem finiteImageConstant (k : Continuous g) (f : (g '' Twice).Finite)
    (i : s∈Twice) (j : t∈Twice) : g s=g t := by
  have b (x y) (u : x∈Twice) (v : y∈Twice) : g y≤g x := by
    by_contra! w
    exact (Ioo_infinite w).not_finite (f.subset (Ioo_subset_Icc_self.trans
      (isPreconnected_Icc.intermediate_value u v k.continuousOn)))
  exact le_antisymm (b t s j i) (b s t i j)

#print axioms plateauLevels
#print axioms finiteImageConstant
end Rhombus
