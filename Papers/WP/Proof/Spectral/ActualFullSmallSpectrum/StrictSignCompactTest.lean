import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.GeneralizedNodalForm
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.LiftLinearity

/-! A strict subquarter graph vector gives one compact smooth test whose
support stays in a fixed strictly positive or strictly negative level set. -/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped UpperHalfPlane MatrixGroups ContDiff ComplexConjugate

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Stage1.CriticalTrials

attribute [local instance] Classical.propDecidable

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_positive_quarter_of_all_positive_compact_tests
    (u g : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hg : MemLp g 2 (ActualPDE.surfaceArea Γ))
    (hGraph : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = g (OrbitSurface.projection Γ z))
    (huReal : ∀ p, (u p).im = 0)
    (hTests : ∀ (w : ActualPDE.Surface Γ → ℂ) (hw : ActualPDE.IsSmoothSquareIntegrable Γ w),
      HasCompactSupport w → tsupport w ⊆ {p | 0 < (u p).re} →
        (1 / 4 : ℝ) * (∫ p, ‖w p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) ≤ ∫ p,
          complexSurfaceGradientDensity Γ w (hw.1.of_le (by simp)) p ∂ActualPDE.surfaceArea Γ) :
    (1 / 4 : ℝ) * (∫ p in {p | 0 < (u p).re}, ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) ≤
      (∫ p in {p | 0 < (u p).re}, conj (u p) * g p ∂ActualPDE.surfaceArea Γ).re := by
  let D : Set (ActualPDE.Surface Γ) := {p | 0 < (u p).re}
  have hD : IsOpen D := isOpen_lt continuous_const (Complex.continuous_re.comp
    (actual_complex_surface_continuous Γ u (hu.1.of_le (by simp))))
  obtain ⟨w, hw, hwK, _, _, hMass, hEnergy⟩ :=
    actual_open_region_positive_graph_form_approximation Γ u g hu hg hGraph huReal
      D hD (fun _ h => h.2)
  have hMassEq :
      (∫ p, ‖(D ∩ D).indicator u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) =
        ∫ p in D, ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
    rw [← integral_indicator hD.measurableSet, inter_self]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by by_cases hp : p ∈ D <;> simp [hp]
  change Tendsto (fun n => ∫ p, ‖w n p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) atTop
    (𝓝 (∫ p, ‖(D ∩ D).indicator u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ)) at hMass
  rw [hMassEq] at hMass
  have h := le_of_tendsto_of_tendsto (hMass.const_mul (1 / 4)) hEnergy
    (Eventually.of_forall fun n => hTests (w n) (hw n) (hwK n).1 (hwK n).2)
  simpa only [D, inter_self] using h

/-- Strict subquarter energy gives a smooth compact test supported wholly
on one sign. This test can be used for the regular levels near zero. -/
theorem actual_strict_quarter_compact_test_on_one_sign
    (u g : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hg : MemLp g 2 (ActualPDE.surfaceArea Γ))
    (hGraph : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = g (OrbitSurface.projection Γ z))
    (huReal : ∀ p, (u p).im = 0)
    (hRay : (inner ℂ (hu.2.toLp u) (hg.toLp g)).re < (1 / 4 : ℝ) * ‖hu.2.toLp u‖ ^ 2) :
    ∃ (w : ActualPDE.Surface Γ → ℂ) (hw : ActualPDE.IsSmoothSquareIntegrable Γ w),
      HasCompactSupport w ∧
      (tsupport w ⊆ {p | 0 < (u p).re} ∨ tsupport w ⊆ {p | (u p).re < 0}) ∧
      (∫ p, complexSurfaceGradientDensity Γ w (hw.1.of_le (by simp)) p ∂ActualPDE.surfaceArea Γ) <
        (1 / 4 : ℝ) * (∫ p, ‖w p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) := by
  by_contra! hTests
  let μ := ActualPDE.surfaceArea Γ
  let P : Set (ActualPDE.Surface Γ) := {p | 0 < (u p).re}
  let M : Set (ActualPDE.Surface Γ) := {p | (u p).re < 0}
  have hCont := Complex.continuous_re.comp (actual_complex_surface_continuous Γ u (hu.1.of_le (by simp)))
  have hM : MeasurableSet M := (isOpen_lt hCont continuous_const).measurableSet
  have hPM : Disjoint P M := by
    apply Set.disjoint_left.mpr
    intro p hp hm
    exact not_lt_of_ge (show 0 < (u p).re from hp).le hm
  have hp := actual_positive_quarter_of_all_positive_compact_tests Γ u g hu hg hGraph huReal
    (fun w hw hK hP => hTests w hw hK (Or.inl hP))
  have huNeg : ActualPDE.IsSmoothSquareIntegrable Γ (-u) := by
    simpa only [neg_one_smul] using smoothSquareIntegrable_smul Γ (-1) u hu
  have hGraphNeg (z : ℍ) :
      ActualPDE.positiveHyperbolicExpression Γ (-u) z = (-g) (OrbitSurface.projection Γ z) := by
    rw [← neg_one_smul ℂ u, positiveHyperbolicExpression_smul Γ (-1) u hu z, hGraph,
      neg_one_smul, Pi.neg_apply]
  have hRealNeg (p : ActualPDE.Surface Γ) : ((-u) p).im = 0 := by simp [huReal]
  have hm := actual_positive_quarter_of_all_positive_compact_tests Γ (-u) (-g) huNeg hg.neg
    hGraphNeg hRealNeg (fun w hw hK hM => hTests w hw hK (Or.inr (by
      simpa only [Pi.neg_apply, Complex.neg_re, neg_pos] using hM)))
  change (1 / 4 : ℝ) * (∫ p in P, ‖u p‖ ^ 2 ∂μ) ≤ (∫ p in P, conj (u p) * g p ∂μ).re at hp
  have hm' : (1 / 4 : ℝ) * (∫ p in M, ‖u p‖ ^ 2 ∂μ) ≤ (∫ p in M, conj (u p) * g p ∂μ).re := by
    simpa only [M, Pi.neg_apply, Complex.neg_re, neg_pos, norm_neg, map_neg, neg_mul_neg] using hm
  have hZero (p : ActualPDE.Surface Γ) (hp : p ∉ P ∪ M) : u p = 0 := by
    apply Complex.ext
    · exact le_antisymm (le_of_not_gt fun h => hp (Or.inl h)) (le_of_not_gt fun h => hp (Or.inr h))
    · exact huReal p
  have hMassI : Integrable (fun p => ‖u p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have hPairI : Integrable (fun p => conj (u p) * g p) μ := by
    apply (L2.integrable_inner (𝕜 := ℂ) (hu.2.toLp u) (hg.toLp g)).congr
    filter_upwards [MemLp.coeFn_toLp hu.2, MemLp.coeFn_toLp hg] with p huP hgP
    rw [huP, hgP]
    exact RCLike.inner_apply' (u p) (g p)
  have hSum (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : ActualPDE.Surface Γ → E) (hf : Integrable f μ)
      (hfZero : ∀ p, u p = 0 → f p = 0) :
      (∫ p, f p ∂μ) = (∫ p in P, f p ∂μ) + ∫ p in M, f p ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => hfZero p (hZero p hp)),
      setIntegral_union hPM hM hf.integrableOn hf.integrableOn]
  have hInner : (∫ p, conj (u p) * g p ∂μ) = inner ℂ (hu.2.toLp u) (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hu.2, MemLp.coeFn_toLp hg] with p huP hgP
    rw [huP, hgP]
    exact (RCLike.inner_apply' (u p) (g p)).symm
  apply (not_lt_of_ge _ hRay)
  rw [← hInner, complexLp_norm_sq_eq_integral hu.2,
    hSum ℝ _ hMassI (fun p h => by simp [h]), hSum ℂ _ hPairI (fun p h => by simp [h]),
    Complex.add_re, mul_add]
  exact add_le_add hp hm'

end WP.V5.Spectral.Classical
