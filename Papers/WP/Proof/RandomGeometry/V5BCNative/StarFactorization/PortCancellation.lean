import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.OrdinaryKernels

/-! Exact cancellation of the K-size bias with the uniform choice among the
K ACTUAL black ports. It retains the root angles, vertex, corner and area
point and every other actual child; it does not assert a finite-size RN law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

def attachAllPorts (d : RootDecoration) : Measure CompleteDecoration :=
  Measure.sum (fun I : BlackPort d.1 => completeAtPort d I)

theorem measurable_attachAllPorts : Measurable attachAllPorts := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  apply Measure.measurable_of_measurable_coe
  intro A hA
  change Measurable (fun d : Coordinates p.shape × PatchRootMark p => attachAllPorts ⟨p,d⟩ A)
  simp only [attachAllPorts,Measure.sum_apply _ hA]
  apply Measurable.tsum
  intro I
  exact (Measure.measurable_coe hA).comp (measurable_completeAtPort p I)

def allPortsCompleteLaw : Measure CompleteDecoration := rootDecorationQ.bind attachAllPorts

theorem blackPort_factor_cancel (p : PatchShape) (a : ℝ≥0∞) :
    (blackPorts p : ℝ≥0∞) * ((blackPorts p : ℝ≥0∞)⁻¹ * a) = a := by
  rw [← mul_assoc,ENNReal.mul_inv_cancel]
  · exact one_mul a
  · exact_mod_cast (Nat.ne_of_gt (blackPorts_pos p))
  · exact ENNReal.natCast_ne_top _

theorem infiniteCompleteDecorationLaw_apply (A : Set CompleteDecoration) (hA : MeasurableSet A) :
    infiniteCompleteDecorationLaw A = expectedChildren⁻¹ *
      ∫⁻ d, ∑' I : BlackPort d.1, completeAtPort d I A ∂rootDecorationQ := by
  rw [infiniteCompleteDecorationLaw,sizeBiasedRootQ,
    Measure.bind_smul _ _ measurable_attachCompleteDecoration.aemeasurable,
    Measure.smul_apply,smul_eq_mul,
    Measure.bind_apply hA measurable_attachCompleteDecoration.aemeasurable]
  have hg : Measurable (fun d : RootDecoration => attachCompleteDecoration d A) :=
    (Measure.measurable_coe hA).comp measurable_attachCompleteDecoration
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_rootDecorationK hg]
  congr 1
  apply lintegral_congr
  intro d
  change (blackPorts d.1 : ℝ≥0∞) * attachCompleteDecoration d A = _
  rw [attachCompleteDecoration_sum,Measure.smul_apply,Measure.sum_apply _ hA,smul_eq_mul]
  exact blackPort_factor_cancel d.1 _

theorem infiniteCompleteDecorationLaw_port_cancellation :
    infiniteCompleteDecorationLaw = expectedChildren⁻¹ • allPortsCompleteLaw := by
  ext A hA
  rw [infiniteCompleteDecorationLaw_apply A hA,Measure.smul_apply,smul_eq_mul,
    allPortsCompleteLaw,Measure.bind_apply hA measurable_attachAllPorts.aemeasurable]
  congr 1
  apply lintegral_congr
  intro d
  exact (Measure.sum_apply _ hA).symm

end WP.V5.Brownian.BC.StarFactor
