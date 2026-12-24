import Papers.WP.Proof.Spectral.RegularizedVariationComponents.EisensteinEndpointNonzero
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.PoleOrder

/-! The endpoint-inclusive determinant count on the actual one-cusp surface. -/

noncomputable section

set_option autoImplicit false

open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount

open Set WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open SourceProposal ResidualPoleProposal

/-- With one actual cusp, the full actual right-half-plane divisor contains
the constant-mode pole with multiplicity one. Its total multiplicity still
has the original topological bound. -/
theorem original_one_cusp_scattering_pole_count
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hC : C.count = 1) :
    ∃ (M : ℕ) (s : Fin M → ℝ),
      (∀ j, 1 / 2 < s j ∧ s j ≤ 1) ∧
      actualPoleDictionary (scatteringDeterminant Γ C E) s ∧
      poleMultiplicity s (1 : ℂ) = 1 ∧
      M ≤ 2 * CompleteFiniteType.geometricGenus Γ hf + CompleteFiniteType.cuspNumber Γ - 2 := by
  obtain ⟨M, s, hs, hdict, hcount⟩ := original_scattering_pole_count Γ C E hE hf
  have hp := ResidualEndpoint.actual_one_cusp_determinant_endpoint_pole Γ C E hE hf hC
  have hpos := (hdict 1 (by norm_num)).2.1.mp hp
  obtain ⟨_, _, _, _, _, _, hEndpoint⟩ :=
    actual_residual_pole_order_and_rank Γ C E
      (ActualOperator.closedDifferentialGraph_singleValued Γ) hE hf
      M s hdict 1 (by norm_num) le_rfl
  have hposReal : 0 < poleMultiplicity s ((1 : ℝ) : ℂ) :=
    by simpa only [Complex.ofReal_one] using hpos
  have hOne := ((hEndpoint rfl).2 hposReal).1
  exact ⟨M, s, hs, hdict, by simpa only [Complex.ofReal_one] using hOne, hcount⟩

end WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount
