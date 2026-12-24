import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.PortLive
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.PortCancellation

/-! Exact integration over the SAME native marked root q. The finite live
measure sums the genuine disjoint large-port events, then integrates all
continuous root coordinates. No root normalizer asymptotic is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

def attachLivePorts (n : ℕ) (d : RootDecoration) : Measure CompleteDecoration :=
  Measure.sum (fun I : BlackPort d.1 => portLiveMeasure n d I)

theorem attachLivePorts_eq (n : ℕ) (d : RootDecoration) :
    attachLivePorts n d = (attachAllPorts d).withDensity (sideLikelihood n) := by
  simp only [attachLivePorts,portLiveMeasure_eq_density,attachAllPorts,withDensity_sum]

theorem measurable_livePortKernel (n : ℕ) : Measurable (attachLivePorts n) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [attachLivePorts_eq,withDensity_apply _ hA,← lintegral_indicator hA]
  exact (Measure.measurable_lintegral ((measurable_sideLikelihood n).indicator hA)).comp
    measurable_attachAllPorts

def allPortsLiveLaw (n : ℕ) : Measure CompleteDecoration := rootDecorationQ.bind (attachLivePorts n)

theorem allPortsLiveLaw_eq_density (n : ℕ) :
    allPortsLiveLaw n = allPortsCompleteLaw.withDensity (sideLikelihood n) := by
  ext A hA
  rw [allPortsLiveLaw,Measure.bind_apply hA (measurable_livePortKernel n).aemeasurable,
    withDensity_apply _ hA,← lintegral_indicator hA,allPortsCompleteLaw,
    Measure.lintegral_bind measurable_attachAllPorts.aemeasurable
      ((measurable_sideLikelihood n).indicator hA).aemeasurable]
  apply lintegral_congr
  intro d
  rw [attachLivePorts_eq,withDensity_apply _ hA,← lintegral_indicator hA]

theorem normalizedLiveLaw_eq_RN (n : ℕ) (hE0 : expectedChildren ≠ 0)
    (hEtop : expectedChildren ≠ ∞) :
    (rootNormalizer n)⁻¹ • allPortsLiveLaw n =
      infiniteCompleteDecorationLaw.withDensity (rootLikelihood n) := by
  rw [allPortsLiveLaw_eq_density,infiniteCompleteDecorationLaw_port_cancellation,
    withDensity_smul_measure]
  have hd : rootLikelihood n = fun d =>
      (expectedChildren * (rootNormalizer n)⁻¹) * sideLikelihood n d := by
    funext d
    rw [rootLikelihood_eq,div_eq_mul_inv]
    ac_rfl
  rw [hd]
  change (rootNormalizer n)⁻¹ • allPortsCompleteLaw.withDensity (sideLikelihood n) =
    expectedChildren⁻¹ • allPortsCompleteLaw.withDensity
      ((expectedChildren * (rootNormalizer n)⁻¹) • sideLikelihood n)
  rw [withDensity_smul _ (measurable_sideLikelihood n)]
  rw [smul_smul]
  congr 1
  rw [← mul_assoc,ENNReal.inv_mul_cancel hE0 hEtop]
  simp

end WP.V5.Brownian.BC.StarFactor
