import Papers.WP.Proof.Spectral.Huang.ActualResolvent.Locality
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualCorrection.Realization
import Papers.WP.Proof.Spectral.Huang.OrbitalMoments.Polynomial

/-! The original weighted distribution identity (15.9), on the same
canonical Huang coefficients and positive exceptional measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Distributions
universe u v w

namespace WP.V5.Spectral.ActualDistribution

open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving

/-- The actual (T_2) of (15.9), with its polynomial moments and
positive Radon restriction on the same source. Compact tests
represent a polynomial by its germ near the full closed support. -/
theorem actual_critical_weighted_distribution_of_realization {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) (V : ActualExceptionalRealization G H A b) :
    ∃ T : ComplexDistribution,
      let a := huangMultiplierA b
      let E := V.extension
      (∀ φ : RealTest, T φ = ((E.functional 3 φ-2*E.functional 2 φ+E.functional 1 φ : ℝ) : ℂ)) ∧
      Distribution.dsupport (fun φ : RealTest => T φ) ⊆ Icc 0 a ∧
      IsCompact (Distribution.dsupport (fun φ : RealTest => T φ)) ∧
      (∀ (φ : RealTest) (Z : ℝ), JetBound (2*E.exponent+2) a φ Z →
        ‖T φ‖ ≤ 38*E.normConstant*Z) ∧
      (∀ φ : RealTest, tsupport (φ : ℝ → ℝ) ⊆ Ioi 1 →
        Integrable (fun x : AboveOne => x.val*φ x.val) V.eta ∧
        T φ = ((∫ x : AboveOne, x.val*φ x.val ∂V.eta : ℝ) : ℂ)) ∧
      (∀ (j : ℕ), 1 ≤ j → ∃ φ : RealTest, ∀ x ∈ Icc 0 a,
        (φ : ℝ → ℝ) =ᶠ[𝓝 x] (fun u => u^(j-1))) ∧
      ∀ (j : ℕ), 1 ≤ j → ∀ φ : RealTest,
        (∀ x ∈ Icc 0 a, (φ : ℝ → ℝ) =ᶠ[𝓝 x] (fun u => u^(j-1))) →
        T φ = (correctionW2 G H A (huangConvolutionTest b j) : ℂ) := by
  let E := V.extension
  obtain ⟨T,hT,hSupport,hCompact⟩ := actual_weighted_second_compact_distribution_exists G H A B W D b E
  refine ⟨T,hT,hSupport,hCompact,?_,?_,?_,?_⟩
  · intro φ Z hZ
    change ‖T φ‖ ≤ 38*E.normConstant*Z
    have h1 := ActualResponse.actual_extension_jet_bound G H A B W D b E 1 le_rfl φ φ.contDiff Z hZ
    have h2 := ActualResponse.actual_extension_jet_bound G H A B W D b E 2 (by decide) φ φ.contDiff Z hZ
    have h3 := ActualResponse.actual_extension_jet_bound G H A B W D b E 3 (by decide) φ φ.contDiff Z hZ
    norm_num at h1 h2 h3
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have h3' := abs_le.mp h3
    rcases h1' with ⟨h1l,h1u⟩
    rcases h2' with ⟨h2l,h2u⟩
    rcases h3' with ⟨h3l,h3u⟩
    rw [hT,Complex.norm_real,Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> nlinarith only [h1l,h1u,h2l,h2u,h3l,h3u]
  · intro φ hφ
    obtain ⟨hInt,hPair⟩ := V.weighted (φ : ℝ → ℝ) ⟨φ.contDiff,φ.hasCompactSupport,hφ⟩
    refine ⟨hInt,?_⟩
    rw [hT]
    exact congrArg (fun x : ℝ => (x:ℂ)) hPair
  · intro j _
    let a := huangMultiplierA b
    have ha : 0 ≤ a := by linarith [bump_multiplier_gt_one b]
    obtain ⟨χ,hχ⟩ := ActualResolvent.exists_interval_test_cutoff a ha
    let f : ℝ → ℝ := fun x => χ x*x^(j-1)
    have hf : ContDiff ℝ (⊤ : ℕ∞) f := χ.contDiff.mul (contDiff_id.pow _)
    have hcf : HasCompactSupport f := χ.hasCompactSupport.mul_right
    let φ : RealTest := ⟨f,hf,hcf,subset_univ _⟩
    refine ⟨φ,fun x hx => ?_⟩
    filter_upwards [hχ x hx] with y hy
    change χ y*y^(j-1) = _
    rw [hy,one_mul]
  · intro j hj φ hφ
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x^(j-1)) := contDiff_id.pow _
    have he (n : ℕ) (hn : 1 ≤ n) :=
      ActualResolvent.actual_extension_eq_of_germ E n hn φ _ φ.contDiff hf hφ
    rw [hT,he 3 (by decide),he 2 (by decide),he 1 le_rfl]
    exact congrArg (fun x : ℝ => (x:ℂ))
      (ActualOrbitalMoments.actual_extension_positive_moment G H A b E j hj)

/-- The original same-source weighted distribution and its actual Radon measure. -/
theorem original_critical_weighted_distribution {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (b : HuangBump) :
    ∃ V : ActualExceptionalRealization G H A b, ∃ T : ComplexDistribution,
      let a := huangMultiplierA b
      let E := V.extension
      (∀ φ : RealTest, T φ = ((E.functional 3 φ-2*E.functional 2 φ+E.functional 1 φ : ℝ) : ℂ)) ∧
      Distribution.dsupport (fun φ : RealTest => T φ) ⊆ Icc 0 a ∧
      IsCompact (Distribution.dsupport (fun φ : RealTest => T φ)) ∧
      (∀ (φ : RealTest) (Z : ℝ), JetBound (2*E.exponent+2) a φ Z →
        ‖T φ‖ ≤ 38*E.normConstant*Z) ∧
      (∀ φ : RealTest, tsupport (φ : ℝ → ℝ) ⊆ Ioi 1 →
        Integrable (fun x : AboveOne => x.val*φ x.val) V.eta ∧
        T φ = ((∫ x : AboveOne, x.val*φ x.val ∂V.eta : ℝ) : ℂ)) ∧
      (∀ (j : ℕ), 1 ≤ j → ∃ φ : RealTest, ∀ x ∈ Icc 0 a,
        (φ : ℝ → ℝ) =ᶠ[𝓝 x] (fun u => u^(j-1))) ∧
      ∀ (j : ℕ), 1 ≤ j → ∀ φ : RealTest,
        (∀ x ∈ Icc 0 a, (φ : ℝ → ℝ) =ᶠ[𝓝 x] (fun u => u^(j-1))) →
        T φ = (correctionW2 G H A (huangConvolutionTest b j) : ℂ) := by
  obtain ⟨V⟩ := ActualMeanCorrection.exists_actual_source_exceptional_realization G H A B W D b
  obtain ⟨T,h⟩ := actual_critical_weighted_distribution_of_realization G H A B W D b V
  exact ⟨V,T,h⟩

end WP.V5.Spectral.ActualDistribution
