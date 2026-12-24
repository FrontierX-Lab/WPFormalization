import Papers.WP.Proof.Spectral.OperatorFormCore.GraphCoreSpectralLowerBound
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCompactGreen
import Papers.WP.Proof.Spectral.PattersonSullivan.SupersolutionGradient
import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.CompactGradientPair
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A positive twice differentiable supersolution bounds the original quotient spectrum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set InnerProductSpace
open scoped ComplexConjugate ContDiff MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Spectral.OperatorFormCore WP.V5.Stage1.CriticalTrials

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The quadratic lower bound of a positive supersolution holds on the literal
compact smooth graph of the same quotient. -/
theorem compactCore_quadratic_lowerBound_of_positive_supersolution
    (φ w : ActualPDE.Surface Γ → ℝ) (hPositive : ∀ q, 0 < φ q)
    (hφ : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift Γ (fun q => (φ q : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) (hw : Continuous w)
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (fun q => (φ q : ℂ)) z =
      (w (OrbitSurface.projection Γ z) : ℂ))
    (b : ℝ) (hLower : ∀ q, b * φ q ≤ w q) (p : H Γ × H Γ)
    (hp : p ∈ compactCoreGraph Γ) : b * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re := by
  obtain ⟨u, v, hu, hv, hC, hΔu, hpU, hpV⟩ := (compactCoreGraph_mem_iff Γ p).mp hp
  let μ := ActualPDE.surfaceArea Γ
  let ν := volume.restrict (OrbitSurface.fundamentalDomain Γ)
  let π := OrbitSurface.projection Γ
  let U := ActualPDE.zeroExtendedLift Γ u
  let Φ := ActualPDE.zeroExtendedLift Γ (fun q => (φ q : ℂ))
  let P (z : ℂ) := (Φ z).re
  let η (q : ActualPDE.Surface Γ) : ℂ := (((u q).re ^ 2 + (u q).im ^ 2) / φ q : ℝ)
  let T := ActualPDE.zeroExtendedLift Γ η
  have hΦ : (fun z => (P z : ℂ)) = Φ := by
    funext z
    by_cases h : 0 < z.im <;> simp [P, Φ, ActualPDE.zeroExtendedLift, h]
  have hLift : T = positiveSupersolutionTest U P := by
    funext z
    by_cases h : 0 < z.im <;>
      simp [T, η, P, Φ, U, positiveSupersolutionTest, ActualPDE.zeroExtendedLift, h]
  have hUp : IsOpen UpperHalfPlane.upperHalfPlaneSet := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hU₁ : ContDiffOn ℝ 1 U UpperHalfPlane.upperHalfPlaneSet := hu.1.of_le (by simp)
  have hΦ₁ : ContDiffOn ℝ 1 Φ UpperHalfPlane.upperHalfPlaneSet := hφ.of_le (by decide)
  have hP₁ : ContDiffOn ℝ 1 P UpperHalfPlane.upperHalfPlaneSet :=
    Complex.reCLM.contDiff.comp_contDiffOn hΦ₁
  have hPPos (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) : 0 < P z := by
    simpa only [P, Φ, zeroExtendedLift_coe Γ _ (⟨z, hz⟩ : ℍ), Complex.ofReal_re] using
      hPositive (π (⟨z, hz⟩ : ℍ))
  have hT₁ : ContDiffOn ℝ 1 T UpperHalfPlane.upperHalfPlaneSet := by
    rw [hLift]
    have hUre := Complex.reCLM.contDiff.comp_contDiffOn hU₁
    have hUim := Complex.imCLM.contDiff.comp_contDiffOn hU₁
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((hUre.pow 2).add (hUim.pow 2)).div hP₁ (fun z hz => (hPPos z hz).ne'))
  have hηC : HasCompactSupport η := by
    apply hC.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro q hq
    exact fun hu0 => hq (by simp [η, hu0])
  have hη := actual_complex_surface_continuous Γ η hT₁
  have hηw : Integrable (fun q => conj (η q) * (w q : ℂ)) μ :=
    ((Complex.continuous_conj.comp hη).mul (Complex.continuous_ofReal.comp hw)).integrable_of_hasCompactSupport
      (hηC.comp_left (map_zero (starRingEnd ℂ))).mul_right
  have hPair : Integrable (fun z : ℍ => hyperbolicGradientPair T Φ z) ν :=
    integrable_actual_compact_gradient_pair Γ η (fun q => (φ q : ℂ)) hT₁ hΦ₁ hηC
  have hSqPair : Integrable (fun z : ℍ => hyperbolicGradientPair U U z) ν :=
    integrable_actual_compact_gradient_pair Γ u u hU₁ hU₁ hC
  have hPicone (z : ℍ) : (hyperbolicGradientPair T Φ z).re ≤ (hyperbolicGradientPair U U z).re := by
    have hz : (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := z.im_pos
    have hD (f : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f UpperHalfPlane.upperHalfPlaneSet) :
        DifferentiableAt ℝ f (z : ℂ) := (hf.contDiffAt (hUp.mem_nhds hz)).differentiableAt (by decide)
    have hDP := (hP₁.contDiffAt (hUp.mem_nhds hz)).differentiableAt (by decide)
    have h := positiveSupersolution_gradient_le U P z (hD U hU₁) hDP (hPPos z hz)
    simpa only [hΦ, ← hLift] using h
  have hMass : Integrable (fun q => ‖u q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have hLocalMass (q : ActualPDE.Surface Γ) : b * ‖u q‖ ^ 2 ≤ (conj (η q) * (w q : ℂ)).re := by
    let t := ((u q).re ^ 2 + (u q).im ^ 2) / φ q
    have ht : 0 ≤ t := div_nonneg (by positivity) (hPositive q).le
    calc
      _ = t * (b * φ q) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [t]
        field_simp [(hPositive q).ne']
      _ ≤ t * w q := mul_le_mul_of_nonneg_left (hLower q) ht
      _ = _ := by
        change t * w q = (conj (t : ℂ) * (w q : ℂ)).re
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hNorm : ‖p.1‖ ^ 2 = ∫ q, ‖u q‖ ^ 2 ∂μ := by
    rw [← hpU]
    exact complexLp_norm_sq_eq_integral hu.2
  have hForm : (∫ q, conj (u q) * v q ∂μ) = inner ℂ p.1 p.2 := by
    rw [← hpU, ← hpV, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hu.2, MemLp.coeFn_toLp hv] with q hU hV
    rw [hU, hV]
    exact (RCLike.inner_apply' (u q) (v q)).symm
  have hGreen := quotient_compact_green_of_contDiff_one_two Γ η (fun q => (φ q : ℂ))
    (fun q => (w q : ℂ)) hT₁ hφ hη.aestronglyMeasurable hηC
    (Complex.continuous_ofReal.comp hw).aestronglyMeasurable hΔ
  have hGreenU := quotient_compact_green Γ u u v hu hu hC hv.aestronglyMeasurable hΔu
  calc
    _ = ∫ q, b * ‖u q‖ ^ 2 ∂μ := by rw [hNorm, integral_const_mul]
    _ ≤ ∫ q, (conj (η q) * (w q : ℂ)).re ∂μ :=
      integral_mono (hMass.const_mul _) hηw.re hLocalMass
    _ = ∫ z, (hyperbolicGradientPair T Φ z).re ∂ν :=
      (integral_re hηw).trans ((congrArg Complex.re hGreen).trans (integral_re hPair).symm)
    _ ≤ ∫ z, (hyperbolicGradientPair U U z).re ∂ν :=
      integral_mono hPair.re hSqPair.re hPicone
    _ = _ := (integral_re hSqPair).trans (congrArg Complex.re (hGreenU.symm.trans hForm))

/-- The same supersolution bounds the bottom of the actual quotient Laplacian. -/
theorem actual_spectralBottom_ge_of_positive_supersolution
    [Nontrivial (H Γ)]
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))
    (φ w : ActualPDE.Surface Γ → ℝ) (hPositive : ∀ q, 0 < φ q)
    (hφ : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift Γ (fun q => (φ q : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) (hw : Continuous w)
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (fun q => (φ q : ℂ)) z =
      (w (OrbitSurface.projection Γ z) : ℂ))
    (b : ℝ) (hb : 0 ≤ b) (hLower : ∀ q, b * φ q ≤ w q) :
    b ≤ sInf (PartialSpectral.realSpectrum (laplacian Γ hG)) := by
  have hD : (compactCoreGraph Γ).topologicalClosure = (laplacian Γ hG).graph :=
    (laplacian_graph Γ hG).symm
  exact spectralBottom_least_of_quadraticLowerBound (laplacian Γ hG)
    (laplacian_selfAdjoint Γ hG) (laplacian_isClosed Γ hG) b hb
    (quadratic_lowerBound_of_graphCore _ _ hD b
      (compactCore_quadratic_lowerBound_of_positive_supersolution Γ φ w hPositive hφ hw hΔ b hLower))

end WP.V5.Task2.CriticalMoving.ActualOperator
