module

public import Papers.WP.Proof.Analysis.CauchyJump.CompactDistributionSupport
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Set TopologicalSpace
open scoped Distributions ContDiff

namespace WP.V5.Task2.CriticalMoving.CauchyJump

def supportedProjection {K : Compacts ℝ} (l : ℂ →L[ℝ] ℝ)
    (φ : 𝓓_{K}(ℝ, ℂ)) : SupportTest :=
  TestFunction.ofSupportedIn (subset_univ _) (ContDiffMapSupportedIn.postcompCLM l φ)

@[simp]
theorem supportedProjection_apply {K : Compacts ℝ} (l : ℂ →L[ℝ] ℝ)
    (φ : 𝓓_{K}(ℝ, ℂ)) (x : ℝ) : supportedProjection l φ x = l (φ x) := rfl

private theorem continuous_supportedProjection {K : Compacts ℝ} (l : ℂ →L[ℝ] ℝ) :
    Continuous (supportedProjection l : 𝓓_{K}(ℝ, ℂ) → SupportTest) :=
  (TestFunction.continuous_ofSupportedIn (subset_univ _)).comp
    (ContDiffMapSupportedIn.postcompCLM l).continuous

private theorem supportedProjection_add {K : Compacts ℝ} (l : ℂ →L[ℝ] ℝ)
    (φ ψ : 𝓓_{K}(ℝ, ℂ)) :
    supportedProjection l (φ + ψ) = supportedProjection l φ + supportedProjection l ψ := by
  ext x
  change l (φ x + ψ x) = l (φ x) + l (ψ x)
  exact map_add l _ _

private theorem supportedProjection_re_smul {K : Compacts ℝ} (c : ℂ) (φ : 𝓓_{K}(ℝ, ℂ)) :
    supportedProjection Complex.reCLM (c • φ) =
      c.re • supportedProjection Complex.reCLM φ - c.im • supportedProjection Complex.imCLM φ := by
  ext x
  change (c * φ x).re = c.re * (φ x).re - c.im * (φ x).im
  exact Complex.mul_re c (φ x)

private theorem supportedProjection_im_smul {K : Compacts ℝ} (c : ℂ) (φ : 𝓓_{K}(ℝ, ℂ)) :
    supportedProjection Complex.imCLM (c • φ) =
      c.re • supportedProjection Complex.imCLM φ + c.im • supportedProjection Complex.reCLM φ := by
  ext x
  change (c * φ x).im = c.re * (φ x).im + c.im * (φ x).re
  exact Complex.mul_im c (φ x)

/-- Extend the original real-linear distribution to complex tests of fixed
compact support, preserving its original real and imaginary pairings. -/
def supportedComplexPairing (T : SupportDistribution) (K : Compacts ℝ) :
    𝓓_{K}(ℝ, ℂ) →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun φ ↦ T (supportedProjection Complex.reCLM φ) +
        Complex.I * T (supportedProjection Complex.imCLM φ)
      map_add' := by
        intro φ ψ
        simp only [supportedProjection_add, map_add]
        ring
      map_smul' := by
        intro c φ
        simp only [supportedProjection_re_smul, supportedProjection_im_smul, map_sub, map_add,
          map_smul, Complex.real_smul, RingHom.id_apply, smul_eq_mul]
        conv_rhs => rw [← Complex.re_add_im c]
        ring_nf
        simp [Complex.I_sq]
        ring }
  cont := by
    exact (T.continuous.comp (continuous_supportedProjection Complex.reCLM)).add
      (continuous_const.mul (T.continuous.comp (continuous_supportedProjection Complex.imCLM)))

@[simp]
theorem supportedComplexPairing_apply (T : SupportDistribution) (K : Compacts ℝ)
    (φ : 𝓓_{K}(ℝ, ℂ)) :
    supportedComplexPairing T K φ = T (supportedProjection Complex.reCLM φ) +
      Complex.I * T (supportedProjection Complex.imCLM φ) := rfl

end WP.V5.Task2.CriticalMoving.CauchyJump
