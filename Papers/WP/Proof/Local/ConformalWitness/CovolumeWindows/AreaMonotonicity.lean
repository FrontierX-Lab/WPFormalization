import Papers.WP.Proof.Local.Representation.QuotientArea

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.CovolumeWindows

open WP.V5.Local WP.V5.Local.Representation

/-- The exact original SAME-I Dirichlet domains, including their actual
lexicographic tie rule, are antitone under subgroup inclusion. -/
theorem dirichletDomain_antitone (H Gamma : SurfaceGroup)
    (hHG : H.val.group ≤ Gamma.val.group) :
    dirichletDomain Gamma ⊆ dirichletDomain H := by
  intro z hz a
  exact hz ⟨a.val, hHG a.property⟩

/-- Actual physical quotient area is monotone in the reverse direction of
subgroup inclusion. No abstract covolume or index formula replaces that area. -/
theorem actualArea_le_of_subgroup (H Gamma : SurfaceGroup)
    (hHG : H.val.group ≤ Gamma.val.group) :
    area Gamma univ ≤ area H univ := by
  rw [area_univ, area_univ]
  exact measure_mono (dirichletDomain_antitone H Gamma hHG)

/-- The real low-covolume subgroup cannot occur once the original larger
surface's ACTUAL area exceeds the bound. Infinite subgroup area is allowed. -/
theorem not_low_covolume_subgroup (Gamma : SurfaceGroup) (M : ℝ≥0∞)
    (hM : M < area Gamma univ) :
    ¬ ∃ H : SurfaceGroup, H.val.group ≤ Gamma.val.group ∧ area H univ ≤ M := by
  rintro ⟨H, hHG, hH⟩
  exact (not_le_of_gt hM) ((actualArea_le_of_subgroup H Gamma hHG).trans hH)

end WP.V5.Local.ConformalWitness.CovolumeWindows
