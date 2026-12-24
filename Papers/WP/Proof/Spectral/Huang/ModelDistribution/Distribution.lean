import Papers.WP.Proof.Spectral.Huang.ModelDistribution.Measure
import Papers.WP.Proof.Spectral.Huang.ActualDistribution.Compact

/-! The actual finite-waist weighted measure defines a genuine compact
Mathlib distribution, without asserting local finiteness of eta at x=1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelDistribution
open MeasureTheory Set TopologicalSpace CriticalCountProof CriticalMeanProof
open WP.V5.Task2.CriticalMoving
open scoped _root_.Topology Distributions

def finiteModelDistribution (b : HuangBump) (S : ℝ) : ComplexDistribution :=
  Distribution.ofFun (⊤ : Opens ℝ) (fun _ : ℝ => (1 : ℂ)) (finiteWeightedModel b S) ⊤

lemma finite_model_distribution_apply (b : HuangBump) (S : ℝ) (phi : RealTest) :
    finiteModelDistribution b S phi = ∫ x : ℝ, (phi x : ℂ) ∂finiteWeightedModel b S := by
  have hf : LocallyIntegrableOn (fun _ : ℝ => (1 : ℂ)) (⊤ : Opens ℝ) (finiteWeightedModel b S) :=
    (integrable_const (1 : ℂ)).locallyIntegrable.locallyIntegrableOn _
  rw [finiteModelDistribution, Distribution.ofFun_apply hf]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by simp)

lemma finite_model_distribution_physical (b : HuangBump) (S : ℝ) (phi : RealTest) :
    finiteModelDistribution b S phi = ∫ s : ℝ in Ioc 0 S,
      ((FunnelLaplace.waistWeight s * modelPoint b s : ℝ) : ℂ) * (phi (modelPoint b s) : ℂ) := by
  rw [finite_model_distribution_apply]
  exact integral_finite_weighted_model b S _ (Complex.continuous_ofReal.comp phi.continuous)

lemma finite_model_distribution_support (b : HuangBump) (S : ℝ) :
    Distribution.dsupport (fun phi : RealTest => finiteModelDistribution b S phi) ⊆ Icc 1 (huangMultiplierA b) := by
  have hv : Distribution.IsVanishingOn (fun phi : RealTest => finiteModelDistribution b S phi)
      (Icc 1 (huangMultiplierA b))ᶜ := by
    intro phi hphi
    change finiteModelDistribution b S phi = 0
    rw [finite_model_distribution_apply]
    apply integral_eq_zero_of_ae
    have hae : ∀ᵐ x ∂finiteWeightedModel b S, x ∈ Icc 1 (huangMultiplierA b) := by
      exact (ae_iff.mpr (finite_weighted_model_supported b S))
    filter_upwards [hae] with x hx
    have hn : x ∉ tsupport phi := fun h => hphi h hx
    change (phi x : ℂ) = 0
    simp only [image_eq_zero_of_notMem_tsupport hn, Complex.ofReal_zero]
  intro x hx
  exact (Distribution.mem_dsupport_iff x).mp hx (Icc 1 (huangMultiplierA b)) hv isClosed_Icc

lemma finite_model_distribution_compact (b : HuangBump) (S : ℝ) :
    IsCompact (Distribution.dsupport (fun phi : RealTest => finiteModelDistribution b S phi)) :=
  isCompact_Icc.of_isClosed_subset Distribution.isClosed_dsupport (finite_model_distribution_support b S)

end WP.V5.Spectral.ModelDistribution
