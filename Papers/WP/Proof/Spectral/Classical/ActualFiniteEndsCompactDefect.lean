import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreEnergyPairing
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CompactRestriction
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives

/-! Assemble the sharp local estimates on finitely many disjoint exterior regions
into a compact energy defect on the original quotient graph. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Stage1.CriticalTrials

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem norm_sq_toLp_eq_integral_raw (u : ActualPDE.Surface Γ → ℂ)
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) :
    ‖hu.toLp u‖ ^ 2 = ∫ q, ‖u q‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
  rw [complexLp_norm_sq_eq_integral]

private theorem norm_sq_restrict_toLp_eq_integral_raw (K : Set (ActualPDE.Surface Γ))
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) :
    ‖quotientL2Restrict Γ K (hu.toLp u)‖ ^ 2 =
      ∫ q in K, ‖u q‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
  rw [quotientL2Restrict_norm_sq]
  apply integral_congr_ae
  exact (ae_restrict_of_ae (MemLp.coeFn_toLp hu)).mono
    fun q h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h

/-- Disjoint end estimates with their mass errors in one compact complement
imply the sharp compact energy defect on the same actual closed differential graph. -/
theorem actual_quarter_compact_defect_of_finite_end_estimates
    {X : Type*} [Fintype X]
    (B T D : X → Set (ActualPDE.Surface Γ))
    (hB : ∀ c, MeasurableSet (B c)) (hT : ∀ c, MeasurableSet (T c))
    (hD : ∀ c, MeasurableSet (D c))
    (hBD : Pairwise (Disjoint on B))
    (hTB : ∀ c, T c ⊆ B c) (hDB : ∀ c, D c ⊆ B c)
    (hDK : ∀ c, D c ⊆ (⋃ d, T d)ᶜ) :
    let K := (⋃ c, T c)ᶜ
    (∀ c (u : ActualPDE.Surface Γ → ℂ) (_hu : ActualPDE.IsSmoothSquareIntegrable Γ u),
      HasCompactSupport u → ∀ e : ActualPDE.Surface Γ → ℝ, Measurable e →
        Integrable e (OrbitSurface.area Γ) → (∀ q, 0 ≤ e q) →
        (∀ z : ℍ, e (OrbitSurface.projection Γ z) =
          z.im ^ 2 * (‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1‖ ^ 2 +
            ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I‖ ^ 2)) →
        (∫ q in T c, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
          4 * (∫ q in B c, e q ∂OrbitSurface.area Γ) +
          4 * (∫ q in D c, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ)) →
    ∀ p ∈ closedDifferentialGraph Γ,
      (1 / 4 : ℝ) * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re +
        (5 / 4 : ℝ) * ‖quotientL2Restrict Γ K p.1‖ ^ 2 := by
  classical
  intro K hLocal
  have hTD : Pairwise (Disjoint on T) := fun c d hcd =>
    (hBD hcd).mono (hTB c) (hTB d)
  have hDD : Pairwise (Disjoint on D) := fun c d hcd =>
    (hBD hcd).mono (hDB c) (hDB d)
  let C : Set (H Γ × H Γ) := {p |
    (1 / 4 : ℝ) * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re +
      (5 / 4 : ℝ) * ‖quotientL2Restrict Γ K p.1‖ ^ 2}
  have hCC : IsClosed C := by
    apply isClosed_le
    · fun_prop
    · exact ((Complex.continuous_re.comp (continuous_fst.inner continuous_snd)).add
        (((quotientL2Restrict Γ K).continuous.comp continuous_fst).norm.pow 2 |>.const_mul (5/4)))
  have hCore : (compactCoreGraph Γ : Set (H Γ × H Γ)) ⊆ C := by
    intro p hp
    obtain ⟨u, v, hu, hv, huC, hUV, hup, hvp⟩ := (compactCoreGraph_mem_iff Γ p).mp hp
    obtain ⟨e, heC, heK, he₀, he, hePair⟩ := exists_compactCore_energy_density_eq_inner Γ p
      hu hv huC hUV hup hvp
    let μ := ActualPDE.surfaceArea Γ
    let m (q : ActualPDE.Surface Γ) := ‖u q‖ ^ 2
    have hm₀ (q : ActualPDE.Surface Γ) : 0 ≤ m q := sq_nonneg _
    have hm : Integrable m μ := (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
    have heI : Integrable e μ := heC.integrable_of_hasCompactSupport heK
    have hmK : ∫ q, m q ∂μ = (∫ q in K, m q ∂μ) + ∫ q in ⋃ c, T c, m q ∂μ := by
      have hMu : K ∪ (⋃ c, T c) = univ := compl_union_self _
      have hBd : Disjoint K (⋃ c, T c) := disjoint_compl_left
      rw [← setIntegral_univ, ← hMu, setIntegral_union hBd (MeasurableSet.iUnion hT)
        (hm.mono_measure Measure.restrict_le_self) (hm.mono_measure Measure.restrict_le_self)]
    have hSum : (∫ q in ⋃ c, T c, m q ∂μ) ≤
        4 * (∫ q, e q ∂μ) + 4 * (∫ q in K, m q ∂μ) := by
      rw [integral_iUnion_fintype hT hTD (fun _ => hm.mono_measure Measure.restrict_le_self)]
      calc
        _ ≤ ∑ c, (4 * (∫ q in B c, e q ∂μ) + 4 * (∫ q in D c, m q ∂μ)) :=
          Finset.sum_le_sum fun c _ => hLocal c u hu huC e heC.measurable heI he₀ he
        _ = 4 * (∫ q in ⋃ c, B c, e q ∂μ) + 4 * (∫ q in ⋃ c, D c, m q ∂μ) := by
          rw [integral_iUnion_fintype hB hBD (fun _ => heI.mono_measure Measure.restrict_le_self),
            integral_iUnion_fintype hD hDD (fun _ => hm.mono_measure Measure.restrict_le_self),
            Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left
            (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall he₀) heI)
            (by norm_num))
          (mul_le_mul_of_nonneg_left
            (integral_mono_measure
              (Measure.restrict_mono (iUnion_subset hDK) le_rfl)
              (Eventually.of_forall hm₀) (hm.mono_measure Measure.restrict_le_self)) (by norm_num))
    have hMass := norm_sq_toLp_eq_integral_raw Γ u hu.2
    have hMassK := norm_sq_restrict_toLp_eq_integral_raw Γ K u hu.2
    change (1 / 4 : ℝ) * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re +
      (5 / 4 : ℝ) * ‖quotientL2Restrict Γ K p.1‖ ^ 2
    rw [← hePair, ← hup, hMass, hMassK]
    linarith only [hmK, hSum]
  exact closure_minimal hCore hCC

end WP.V5.Task2.CriticalMoving.ActualOperator
