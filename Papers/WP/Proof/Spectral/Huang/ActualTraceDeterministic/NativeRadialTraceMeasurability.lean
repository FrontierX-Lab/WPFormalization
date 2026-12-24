import Papers.WP.Proof.Local.BallBorel.QuotientCoordinates
import Papers.WP.Proof.Local.DeckPathBorel.Exists
import Papers.WP.Proof.Local.SamplingCounting.Kernel
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicStripIntegral
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Borel integration of the original radial kernel over the actual moving deck group. -/

noncomputable section
set_option autoImplicit false

open Function MeasureTheory ProbabilityTheory Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.AmbientSpectral

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.SamplingCounting
open WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic

/-- A periodized diagonal on the true PSL deck, expressed using the literal
subgroup-counting measure. -/
def measuredDeckDiagonal (k : ℝ → ℝ) (p : SurfaceGroup × ℍ) : ℝ :=
  ∫ a : PSL2, k (dist p.2 (a • p.2)) ∂subgroupCounting p.1.val

/-- The varying-deck displacement has the existing product Borel structure. -/
private theorem measurable_joint_deck_displacement :
    Measurable (fun p : (SurfaceGroup × ℍ) × PSL2 => dist p.1.2 (p.2 • p.1.2)) := by
  have hz : Measurable (fun p : (SurfaceGroup × ℍ) × PSL2 => p.1.2) := measurable_fst.snd
  have ha := (continuous_smul : Continuous (fun q : PSL2 × ℍ => q.1 • q.2)).measurable.comp
    (measurable_snd.prodMk hz)
  exact hz.dist ha

theorem measurable_measuredDeckDiagonal (k : ℝ → ℝ) (hk : Measurable k) :
    Measurable (measuredDeckDiagonal k) := by
  unfold measuredDeckDiagonal
  let K : Kernel (SurfaceGroup × ℍ) PSL2 :=
    subgroupCountingKernel.comap (Prod.fst : SurfaceGroup × ℍ → SurfaceGroup) measurable_fst
  change Measurable (fun p : SurfaceGroup × ℍ => ∫ a, k (dist p.2 (a • p.2)) ∂K p)
  exact ((hk.comp measurable_joint_deck_displacement).stronglyMeasurable.integral_kernel_prod_right'
    (κ := K)).measurable

/-- Borel integration on the actual Dirichlet representatives, with a given
jointly Borel restriction of those representatives. -/
theorem measurable_measuredDeckTrace (k : ℝ → ℝ) (hk : Measurable k)
    (retained : Set (SurfaceGroup × ℍ)) (hRetained : MeasurableSet retained) :
    Measurable (fun Γ : SurfaceGroup =>
      ∫ z : ℍ, (retained ∩ {p : SurfaceGroup × ℍ | p.2 ∈ dirichletDomain p.1}).indicator
        (measuredDeckDiagonal k) (Γ, z) ∂volume) := by
  have hSet := hRetained.inter WP.V5.Local.BallBorel.measurableSet_dirichletDomain_joint
  have hFn := ((measurable_measuredDeckDiagonal k hk).indicator hSet).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℍ)) hFn).measurable

end WP.V5.AmbientSpectral
