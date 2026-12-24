import Papers.WP.Proof.External.ActualEisensteinResidualCompleteness
import Papers.WP.Proof.Spectral.Cusps.ActualCuspPullback
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualCount
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements

/-! The pointwise determinant-order estimate on the original scattering
matrix, with the actual residual rather than full positive eigenspace.
The endpoint uses the one-dimensional actual zero eigenspace. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane ENNReal Topology BigOperators

namespace WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount
open Set Filter MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open PartialSpectral SourceProposal ResidualPoleProposal
open WP.V5.Stage1.ResidualCompletenessCandidate

private theorem rank_gram_le_extendedDimension
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (n : ℕ) (w : Fin n → H) (hw : ∀ a, w a ∈ V)
    (R : Matrix (Fin n) (Fin n) ℂ) (hGram : ∀ a b, R a b = inner ℂ (w b) (w a)) :
    (R.rank : ℝ≥0∞) ≤ extendedDimension V := by
  obtain ⟨q, B, u, hu, huV, hB⟩ := residue_classes_submodule_gram_basis V n w hw
  have hR : R = B * B.conjTranspose := by
    ext a b
    exact (hGram a b).trans (hB a b).symm
  have hRank : R.rank ≤ q := by
    rw [hR]
    exact (Matrix.rank_mul_le_left B B.conjTranspose).trans (Matrix.rank_le_width B)
  have hDim : (q : ℝ≥0∞) ≤ extendedDimension V :=
    le_iSup_of_le q (le_iSup_of_le ⟨u, hu, huV⟩ le_rfl)
  exact (by exact_mod_cast hRank : (R.rank : ℝ≥0∞) ≤ q).trans hDim

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
variable (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)

include hE hf in
/-- The local order readout suffices to compare determinant multiplicity
with the rank of the scattering residue on the physical residual interval. -/
theorem actual_residual_pole_order_and_rank_of_order
    (M : ℕ) (s : Fin M → ℝ) (σ : ℝ) (hhalf : 1 / 2 < σ) (hone : σ ≤ 1)
    (hOrder : 0 < poleMultiplicity s (σ : ℂ) →
      meromorphicOrderAt (scatteringDeterminant Γ C E) (σ : ℂ) =
        ((-(poleMultiplicity s (σ : ℂ) : ℤ)) : WithTop ℤ)) :
    ∃ (R : Matrix (Fin C.count) (Fin C.count) ℂ)
      (Hreg : ℂ → Matrix (Fin C.count) (Fin C.count) ℂ),
      (∀ a b, AnalyticAt ℂ (fun z => Hreg z a b) (σ : ℂ)) ∧
      scatteringMatrix Γ C E =ᶠ[𝓝[≠] (σ : ℂ)]
        (fun z => Hreg z + (z - (σ : ℂ))⁻¹ • R) ∧
      poleMultiplicity s (σ : ℂ) ≤ R.rank ∧
      (σ < 1 → (R.rank : ℝ≥0∞) ≤
        extendedDimension (Cusps.residualEigenspace C hG (σ * (1 - σ)))) ∧
      (σ = 1 → R.rank ≤ 1 ∧
        (0 < poleMultiplicity s (σ : ℂ) → poleMultiplicity s (σ : ℂ) = 1 ∧ R.rank = 1)) := by
  obtain ⟨w, R, Hreg, hw, hresidue, hGram, hH, hLaurent⟩ :=
    Classical.actual_eisenstein_residue_gram Γ C E hG hE hf σ hhalf hone
  have hMultiplicity : poleMultiplicity s (σ : ℂ) ≤ R.rank := by
    by_cases hPole : 0 < poleMultiplicity s (σ : ℂ)
    · exact WP.V5.Stage1.ResidueRank.actual_scattering_pole_multiplicity_le_rank Γ C E hE
        R Hreg (σ : ℂ) hH hLaurent _ (hOrder hPole)
    · exact (Nat.eq_zero_of_not_pos hPole).le.trans (Nat.zero_le _)
  refine ⟨R, Hreg, hH, hLaurent, hMultiplicity, ?_, ?_⟩
  · intro hlt
    have hSpan := EisensteinResidualClassical.completeness Γ C hG E hE hf
      (Cusps.actual_cusp_fubini_representatives C) (Cusps.actual_cuspClosureIdentification C)
      σ hhalf hlt
    have hwResidual (a : Fin C.count) : w a ∈ Cusps.residualEigenspace C hG (σ * (1 - σ)) := by
      rw [hSpan]
      exact Submodule.subset_span ⟨a, hresidue a⟩
    exact rank_gram_le_extendedDimension _ C.count w hwResidual R hGram
  · intro hσ
    subst σ
    let _ : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨lt_top_iff_ne_top.mpr hf⟩
    have hwZero (a : Fin C.count) : w a ∈ ActualOperator.constants Γ := by
      rw [← ActualOperator.zero_eigenspace_eq_constants Γ hG]
      simpa only [sub_self, mul_zero] using hw a
    let _ : FiniteDimensional ℂ (ActualOperator.constants Γ) :=
      FiniteDimensional.span_of_finite ℂ (finite_singleton _)
    have hr := rank_gram_le_extendedDimension _ C.count w hwZero R hGram
    rw [WP.V5.Stage1.CriticalMatching.extendedDimension_eq_finrank] at hr
    have hnorm : Module.finrank ℂ (ActualOperator.constants Γ) = 1 :=
      finrank_span_singleton (WP.V5.Spectral.OriginalRayleigh.source_oneL2_ne_zero Γ)
    rw [hnorm] at hr
    have hrank : R.rank ≤ 1 := by exact_mod_cast hr
    exact ⟨hrank, fun hp => ⟨by omega, by omega⟩⟩

include hE hf in
/-- Read the same residue rank bound from the full half-plane divisor. -/
theorem actual_residual_pole_order_and_rank
    (M : ℕ) (s : Fin M → ℝ) (hdict : actualPoleDictionary (scatteringDeterminant Γ C E) s)
    (σ : ℝ) (hhalf : 1 / 2 < σ) (hone : σ ≤ 1) :
    ∃ (R : Matrix (Fin C.count) (Fin C.count) ℂ)
      (Hreg : ℂ → Matrix (Fin C.count) (Fin C.count) ℂ),
      (∀ a b, AnalyticAt ℂ (fun z => Hreg z a b) (σ : ℂ)) ∧
      scatteringMatrix Γ C E =ᶠ[𝓝[≠] (σ : ℂ)]
        (fun z => Hreg z + (z - (σ : ℂ))⁻¹ • R) ∧
      poleMultiplicity s (σ : ℂ) ≤ R.rank ∧
      (σ < 1 → (R.rank : ℝ≥0∞) ≤
        extendedDimension (Cusps.residualEigenspace C hG (σ * (1 - σ)))) ∧
      (σ = 1 → R.rank ≤ 1 ∧
        (0 < poleMultiplicity s (σ : ℂ) → poleMultiplicity s (σ : ℂ) = 1 ∧ R.rank = 1)) := by
  have h := hdict (σ : ℂ) (by simpa only [Complex.ofReal_re])
  exact actual_residual_pole_order_and_rank_of_order Γ C E hG hE hf M s σ hhalf hone
    (fun hPole => h.2.2 (h.2.1.mpr hPole))

include hE hf in
/-- The exact open-half-plane divisor and the original `M_X ≤ 2g+n−2`
count on the same surface. The estimate includes the endpoint `s=1`.
Only the registered ordinary pole, residue-Gram and small-spectrum
inputs are used. -/
theorem original_scattering_pole_count :
    ∃ (M : ℕ) (s : Fin M → ℝ),
      (∀ j, 1 / 2 < s j ∧ s j ≤ 1) ∧
      actualPoleDictionary (scatteringDeterminant Γ C E) s ∧
      M ≤ 2 * CompleteFiniteType.geometricGenus Γ hf + CompleteFiniteType.cuspNumber Γ - 2 := by
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  obtain ⟨M, s, _, _, hs, hdict, _, _, _, _⟩ :=
    Classical.actual_residual_pole_decomposition Γ C E hE hf
  have hCount := actual_pole_dictionary_topological_count Γ C E hG hE hf M s hs hdict
  have hEuler := CompleteFiniteType.negativeEuler_eq Γ hf
  exact ⟨M, s, hs, hdict, by omega⟩

end WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount
