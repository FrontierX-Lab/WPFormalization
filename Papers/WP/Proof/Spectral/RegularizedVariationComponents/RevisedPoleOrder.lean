import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ActualRealPoleDivisor
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.EisensteinEndpointNonzero
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.PoleOrder

/-! The revised pole count in the proof of Theorem 19.4. -/

noncomputable section

set_option autoImplicit false

open Set Filter
open scoped MatrixGroups UpperHalfPlane ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open SourceProposal ResidualPoleProposal WP.V5.Stage1.ResidueRank
open PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

private theorem endpoint_residue_rank_eq_one
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (R : Matrix (Fin C.count) (Fin C.count) ℂ)
    (H : ℂ → Matrix (Fin C.count) (Fin C.count) ℂ)
    (hH : ∀ a b, AnalyticAt ℂ (fun z => H z a b) (1 : ℂ))
    (hLaurent : scatteringMatrix Γ C E =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun z => H z + (z - 1)⁻¹ • R)) (hRank : R.rank ≤ 1) (hC : 0 < C.count) :
    R.rank = 1 := by
  let i : Fin C.count := ⟨0, hC⟩
  have hShift : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
    have hContinuous : Continuous (fun z : ℂ => z - 1) := by fun_prop
    simpa only [sub_self] using
      (hContinuous.continuousAt (x := (1 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  have hAnalytic : Tendsto (fun z : ℂ => H z i i) (𝓝[≠] (1 : ℂ)) (𝓝 (H 1 i i)) :=
    (hH i i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hLimit : Tendsto (fun z : ℂ => (z - 1) * H z i i + R i i)
      (𝓝[≠] (1 : ℂ)) (𝓝 (R i i)) := by
    simpa only [zero_mul, zero_add] using
      (hShift.mul hAnalytic).add (tendsto_const_nhds (x := R i i))
  have hResidue : Tendsto (fun z : ℂ => (z - 1) * scatteringMatrix Γ C E z i i)
      (𝓝[≠] (1 : ℂ)) (𝓝 (R i i)) := by
    refine hLimit.congr' ?_
    filter_upwards [hLaurent, self_mem_nhdsWithin] with z hz hne
    rw [hz]
    change _ = (z - 1) * (H z i i + (z - 1)⁻¹ * R i i)
    rw [mul_add, ← mul_assoc (z - 1), mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul]
  have hEntry := tendsto_nhds_unique hResidue
    (ResidualEndpoint.actual_scattering_width_one_endpoint_residue Γ C E hE hf hC i i)
  have hArea : 0 < (OrbitSurface.area Γ univ).toReal :=
    ENNReal.toReal_pos (CompleteFiniteType.actual_area_positive Γ).ne' hf
  let row : Fin 1 → Fin C.count := fun _ => i
  have hDet : (R.submatrix row row).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    change R i i ≠ 0
    rw [hEntry]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hArea.ne')
  have hLower := Matrix.rank_submatrix_le R row row
  rw [Matrix.rank_of_det_ne_zero hDet, Fintype.card_fin] at hLower
  exact le_antisymm hRank hLower

/-- The counted divisor consists of the actual determinant poles on
`(1/2,1]`, with their orders. The pole order is bounded by the Laurent
residue rank, and the endpoint contributes zero when the determinant has
no pole. The divisor and count are independent of the scattering phase. -/
theorem revised_scattering_pole_order_and_count
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ (M : ℕ) (s : Fin M → ℝ),
      (∀ j, 1 / 2 < s j ∧ s j ≤ 1) ∧
      M ≤ 2 * CompleteFiniteType.geometricGenus Γ hf + CompleteFiniteType.cuspNumber Γ - 2 ∧
      ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 1 →
        MeromorphicAt (scatteringDeterminant Γ C E) (σ : ℂ) ∧
        (meromorphicOrderAt (scatteringDeterminant Γ C E) (σ : ℂ) < 0 ↔
          0 < poleMultiplicity s (σ : ℂ)) ∧
        (meromorphicOrderAt (scatteringDeterminant Γ C E) (σ : ℂ) < 0 →
          meromorphicOrderAt (scatteringDeterminant Γ C E) (σ : ℂ) =
            ((-(poleMultiplicity s (σ : ℂ) : ℤ)) : WithTop ℤ)) ∧
        ∃ (R : Matrix (Fin C.count) (Fin C.count) ℂ)
          (H : ℂ → Matrix (Fin C.count) (Fin C.count) ℂ)
          (G : ℂ → ℂ),
          (∀ a b, AnalyticAt ℂ (fun z => H z a b) (σ : ℂ)) ∧
          scatteringMatrix Γ C E =ᶠ[𝓝[≠] (σ : ℂ)]
            (fun z => H z + (z - (σ : ℂ))⁻¹ • R) ∧
          AnalyticAt ℂ G (σ : ℂ) ∧
          (fun z => (z - (σ : ℂ)) ^ R.rank * scatteringDeterminant Γ C E z) =ᶠ[𝓝[≠] (σ : ℂ)] G ∧
          poleMultiplicity s (σ : ℂ) ≤ R.rank ∧
          (σ < 1 → (R.rank : ℝ≥0∞) ≤ extendedDimension
            (Cusps.residualEigenspace C (ActualOperator.closedDifferentialGraph_singleValued Γ)
              (σ * (1 - σ)))) ∧
          (σ = 1 → (0 < C.count → R.rank = 1) ∧
            poleMultiplicity s (σ : ℂ) =
              if meromorphicOrderAt (scatteringDeterminant Γ C E) (σ : ℂ) < 0 then 1 else 0) := by
  obtain ⟨M, s, hs, hDivisor, hCount⟩ := actual_scattering_real_divisor_count Γ C E hE hf
  refine ⟨M, s, hs, hCount, ?_⟩
  intro σ hHalf hOne
  obtain ⟨hMer, hPole, hOrder⟩ := hDivisor σ hHalf hOne
  obtain ⟨R, H, hH, hLaurent, hRank, hDim, hEndpoint⟩ :=
    actual_residual_pole_order_and_rank_of_order Γ C E
      (ActualOperator.closedDifferentialGraph_singleValued Γ) hE hf M s σ hHalf hOne
      (fun hm => hOrder (hPole.mpr hm))
  obtain ⟨G, hG, hReg⟩ :=
    rank_determinant_regularizer C.count (scatteringMatrix Γ C E) H R (σ : ℂ) hH hLaurent
  refine ⟨hMer, hPole, hOrder, R, H, G, hH, hLaurent, hG, hReg, hRank, hDim, ?_⟩
  intro hOne'
  refine ⟨fun hc => ?_, ?_⟩
  · subst σ
    exact endpoint_residue_rank_eq_one Γ C E hE hf R H
      (by simpa only [Complex.ofReal_one] using hH)
      (by simpa only [Complex.ofReal_one] using hLaurent) (hEndpoint rfl).1 hc
  · split_ifs with hp
    · exact ((hEndpoint hOne').2 (hPole.mp hp)).1
    · exact Nat.eq_zero_of_not_pos (fun hn => hp (hPole.mpr hn))

end WP.V5.Stage1.RegularizedHeat.ResidualFiniteCount
