import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.FiniteDimension
import Papers.WP.Proof.Spectral.CriticalMatching.PartialEigenspaceOrthogonality
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteEigenspaceDimension

/-! The actual embedded point spectrum is locally finite on every bounded
energy band. A uniform compact mass estimate and the original local graph
compactness separate all distinct real eigenvalues. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open PartialSpectral WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.V5.Stage1.CriticalMatching

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
variable (hG : GraphSingleValued (closedDifferentialGraph Γ))

local notation "A" => laplacian Γ hG
local notation "μ" => ActualPDE.surfaceArea Γ

private theorem restrict_embedded_eigenvector_compl_norm_le
    (R : ℝ) (hR : 1/4 ≤ R) :
    ∃ K : Set (ActualPDE.Surface Γ), IsCompact K ∧
      ∀ β ∈ Icc (1/4 : ℝ) R, ∀ u ∈ eigenspace A β, ‖u‖ = 1 →
        ‖quotientL2Restrict Γ Kᶜ u‖ ≤ 1/4 := by
  obtain ⟨K,hK,hTail⟩ := exists_compact_embedded_eigensection_tail_mass_le Γ R (1/16) hR (by norm_num)
  refine ⟨K,hK,fun β hβ u hu huN => ?_⟩
  have huPDE : u ∈ ActualPDE.eigenL2Vectors Γ β :=
    (eigenspace_carrier_eq_pde Γ hG β) ▸ hu
  obtain ⟨u₀, hu₀, huEq⟩ := huPDE
  have hMass := hTail β hβ u₀ hu₀
  rw [huEq,huN,one_pow,mul_one] at hMass
  have hRestr : ‖quotientL2Restrict Γ Kᶜ u‖^2 = ∫ p in Kᶜ, ‖u₀ p‖^2 ∂μ := by
    rw [← huEq, quotientL2Restrict_toLp Γ Kᶜ hu₀.1.2, complexLp_norm_sq_eq_integral]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1/4 : ℝ))).mp
  rw [hRestr]
  nlinarith only [hMass]

/-- The true point spectrum above the continuous threshold has finitely
many distinct eigenvalues in any bounded closed energy interval. -/
theorem finite_actual_embedded_eigenvalues_bounded (R : ℝ) (hR : 1/4 ≤ R) :
    Set.Finite {β : ℝ | β ∈ Icc (1/4 : ℝ) R ∧ IsEigenvalue A β} := by
  classical
  let B := {β : ℝ | β ∈ Icc (1/4 : ℝ) R ∧ IsEigenvalue A β}
  obtain ⟨K,hK,hTail⟩ := restrict_embedded_eigenvector_compl_norm_le Γ hG R hR
  have hChoose (β : B) : ∃ u : H Γ, u ∈ eigenspace A β.val ∧ ‖u‖=1 := by
    obtain ⟨v,hv,hvN⟩ := exists_nonzero_mem (eigenspace A β.val) β.property.2
    refine ⟨((‖v‖ : ℂ)⁻¹) • v, (eigenspace A β.val).smul_mem _ hv,?_⟩
    rw [norm_smul,norm_inv,Complex.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvN)]
  choose v hv hvN using hChoose
  let F (β : B) := quotientL2Restrict Γ K (v β)
  have hRel := totallyBounded_quotient_restricted_laplacian_domain Γ hG K hK
    (max 1 R) (zero_le_one.trans (le_max_left _ _))
  have hImage : TotallyBounded (range F) := by
    apply hRel.subset
    rintro _ ⟨β,rfl⟩
    obtain ⟨hV, hAV⟩ := (mem_eigenspace_iff A β.val (v β)).mp (hv β)
    refine ⟨⟨v β,hV⟩,⟨?_,?_⟩,rfl⟩
    · rw [hvN]
      exact le_max_left _ _
    · rw [hAV, norm_smul, hvN, mul_one, Complex.norm_of_nonneg]
      · exact β.property.1.2.trans (le_max_right _ _)
      · linarith only [β.property.1.1]
  have hSeparation {β γ : B} (hne : β ≠ γ) : 1 ≤ dist (F β) (F γ) := by
    have hAdj : LinearPMap.IsFormalAdjoint A A := by
      have hSa := laplacian_selfAdjoint Γ hG
      have hForm := LinearPMap.adjoint_isFormalAdjoint hSa.dense_domain
      rwa [(LinearPMap.isSelfAdjoint_def.mp hSa)] at hForm
    have hOrth : inner ℂ (v β) (v γ)=0 := (Submodule.isOrtho_iff_inner_eq.mp
      (partial_eigenspaces_orthogonal A hAdj β.val γ.val (Subtype.val_injective.ne hne))) (v β) (hv β) (v γ) (hv γ)
    have hFull : ‖v β - v γ‖^2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hvN, hvN, hOrth]
      norm_num
    have hTailPair : ‖quotientL2Restrict Γ Kᶜ (v β-v γ)‖ ≤ 1/2 := by
      rw [map_sub]
      exact (norm_sub_le _ _).trans (by
        linarith only [hTail β.val β.property.1 _ (hv β) (hvN β),
          hTail γ.val γ.property.1 _ (hv γ) (hvN γ)])
    have hSplit : ‖quotientL2Restrict Γ K (v β-v γ)‖^2 +
        ‖quotientL2Restrict Γ Kᶜ (v β-v γ)‖^2 = ‖v β-v γ‖^2 := by
      let u : H Γ := v β-v γ
      change ‖quotientL2Restrict Γ K u‖^2 + ‖quotientL2Restrict Γ Kᶜ u‖^2 = ‖u‖^2
      have hI : Integrable (fun p => ‖u p‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
      have hu := complexLp_norm_sq_eq_integral (Lp.memLp u)
      rw [Lp.toLp_coeFn] at hu
      rw [quotientL2Restrict_norm_sq, quotientL2Restrict_norm_sq, hu]
      exact integral_add_compl hK.isClosed.measurableSet hI
    have hTailSq := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr hTailPair
    have hMain : (1 : ℝ)^2 ≤ ‖quotientL2Restrict Γ K (v β-v γ)‖^2 := by
      linarith only [hSplit,hFull,hTailSq]
    rw [dist_eq_norm, show F β-F γ = quotientL2Restrict Γ K (v β-v γ) from (map_sub _ _ _).symm]
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hMain
  obtain ⟨T,hT,hCover⟩ := Metric.totallyBounded_iff.mp hImage (1/4) (by norm_num)
  have hCenters (β : B) : ∃ p : T, dist (F β) p < 1/4 := by
    obtain ⟨p,hp,hq⟩ := mem_iUnion₂.mp (hCover (mem_range_self β))
    exact ⟨⟨p,hp⟩,mem_ball.mp hq⟩
  choose center hc using hCenters
  have hInj : Function.Injective center := by
    intro β γ he
    by_contra hne
    have h := dist_triangle (F β) (center β).val (F γ)
    rw [he,dist_comm (center γ).val (F γ)] at h
    have hb := hc β
    rw [he] at hb
    linarith only [h, hb, hc γ, hSeparation hne]
  have : Finite T := hT
  have : Finite B := Finite.of_injective center hInj
  exact Set.toFinite B

/-- Every bounded band above the continuous threshold has finite original
point spectral mass, with the full multiplicity of each embedded eigenvalue. -/
theorem finite_actual_embedded_point_measure_bounded (R : ℝ) (hR : 1/4 ≤ R) :
    pointSpectralMeasure A (Icc (1/4 : ℝ) R) < ⊤ := by
  classical
  let B := {β : ℝ | β ∈ Icc (1/4 : ℝ) R ∧ IsEigenvalue A β}
  have hB : Set.Finite B := finite_actual_embedded_eigenvalues_bounded Γ hG R hR
  let mass (β : ℝ) := (PartialSpectral.multiplicity A β • Measure.dirac β) (Icc (1/4 : ℝ) R)
  have hOutside (β : ℝ) (hβ : β ∉ hB.toFinset) : mass β = 0 := by
    by_cases hI : β ∈ Icc (1/4 : ℝ) R
    · have hZero : eigenspace A β = ⊥ := by
        by_contra hNe
        exact hβ (hB.mem_toFinset.mpr ⟨hI,hNe⟩)
      dsimp only [mass]
      rw [PartialSpectral.multiplicity, hZero, extendedDimension_bot, zero_smul]
      rfl
    · dsimp only [mass]
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc,
        indicator_of_notMem hI, mul_zero]
  have hFinite (β : ℝ) (hβ : β ∈ hB.toFinset) : mass β < ⊤ := by
    have hI : β ∈ Icc (1/4 : ℝ) R := (hB.mem_toFinset.mp hβ).1
    let _ : FiniteDimensional ℂ (eigenspace A β) :=
      finite_dimensional_actual_eigenspace Γ hG β
    dsimp only [mass]
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hI, mul_one,
      PartialSpectral.multiplicity, extendedDimension_eq_finrank]
    exact ENNReal.natCast_lt_top _
  rw [pointSpectralMeasure, Measure.sum_apply _ measurableSet_Icc]
  change ∑' β, mass β < ⊤
  rw [tsum_eq_sum hOutside]
  exact ENNReal.sum_lt_top.mpr hFinite

end WP.V5.Task2.CriticalMoving.ActualOperator
