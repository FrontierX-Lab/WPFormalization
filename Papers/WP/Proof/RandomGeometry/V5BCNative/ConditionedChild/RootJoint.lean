import Papers.WP.Proof.RandomGeometry.V5BCNative.ConditionedChild.PortJoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.RootDisintegration
import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.Normalization

/-! Integrating the exact per-port conditional identity over the SAME native
marked q preserves the full (complete decoration, selected actual child) law.
Only finite products, actual measurable kernels and Giry associativity enter. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.ChildLaw
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

def attachJointPorts (n : ℕ) (d : RootDecoration) : Measure (CompleteDecoration × FiniteTree) :=
  Measure.sum (fun I : BlackPort d.1 => portJointMeasure n d I)

theorem attachJointPorts_eq (n : ℕ) (d : RootDecoration) :
    attachJointPorts n d = (attachLivePorts n d).bind (retainedChildKernel n) := by
  simp only [attachJointPorts,portJointMeasure_conditional_child,attachLivePorts]
  exact (Measure.bind_sum _ _ (retainedChildKernel n).measurable.aemeasurable).symm

theorem measurable_attachJointPorts (n : ℕ) : Measurable (attachJointPorts n) := by
  have he : attachJointPorts n = fun d => (attachLivePorts n d).bind (retainedChildKernel n) :=
    funext (attachJointPorts_eq n)
  rw [he]
  exact (Measure.measurable_bind' (retainedChildKernel n).measurable).comp (measurable_livePortKernel n)

def allPortsJointLaw (n : ℕ) : Measure (CompleteDecoration × FiniteTree) :=
  rootDecorationQ.bind (attachJointPorts n)

theorem allPortsJointLaw_conditional_child (n : ℕ) :
    allPortsJointLaw n = (allPortsLiveLaw n).bind (retainedChildKernel n) := by
  rw [allPortsJointLaw,allPortsLiveLaw,
    Measure.bind_bind (measurable_livePortKernel n).aemeasurable
      (retainedChildKernel n).measurable.aemeasurable]
  congr 1
  exact funext (attachJointPorts_eq n)

def finiteLiveJointLaw (n : ℕ) : Measure (CompleteDecoration × FiniteTree) :=
  (rootNormalizer n)⁻¹ • allPortsJointLaw n

theorem finiteLiveJointLaw_conditional_child (n : ℕ) :
    finiteLiveJointLaw n = ((rootNormalizer n)⁻¹ • allPortsLiveLaw n).bind (retainedChildKernel n) := by
  rw [finiteLiveJointLaw,allPortsJointLaw_conditional_child,
    Measure.bind_smul _ _ (retainedChildKernel n).measurable.aemeasurable]

theorem finiteLiveJointLaw_RN (n : ℕ) (hE0 : expectedChildren ≠ 0) (hEtop : expectedChildren ≠ ∞) :
    finiteLiveJointLaw n =
      (infiniteCompleteDecorationLaw.withDensity (rootLikelihood n)).bind (retainedChildKernel n) := by
  rw [finiteLiveJointLaw_conditional_child,normalizedLiveLaw_eq_RN n hE0 hEtop]

theorem finiteLiveJointLaw_RN_of_finite (n : ℕ) (ht : biasedRootPatchMeasure univ ≠ ∞)
    (hEtop : expectedChildren ≠ ∞) :
    finiteLiveJointLaw n =
      (infiniteCompleteDecorationLaw.withDensity (rootLikelihood n)).bind (retainedChildKernel n) :=
  finiteLiveJointLaw_RN n (ne_of_gt (NativeQ.expectedChildren_pos_of_finite ht)) hEtop

theorem allPortsJointLaw_first (n : ℕ) :
    (allPortsJointLaw n).map Prod.fst = allPortsLiveLaw n := by
  ext A hA
  have hP := hA.preimage (measurable_fst : Measurable (Prod.fst : CompleteDecoration × FiniteTree → _))
  rw [Measure.map_apply measurable_fst hA,allPortsJointLaw,
    Measure.bind_apply hP (measurable_attachJointPorts n).aemeasurable,
    allPortsLiveLaw,Measure.bind_apply hA (measurable_livePortKernel n).aemeasurable]
  apply lintegral_congr
  intro d
  rw [attachJointPorts,Measure.sum_apply _ hP,attachLivePorts,Measure.sum_apply _ hA]
  apply tsum_congr
  intro I
  rw [← Measure.map_apply measurable_fst hA,portJointMeasure_first]

theorem finiteLiveJointLaw_first (n : ℕ) :
    (finiteLiveJointLaw n).map Prod.fst = (rootNormalizer n)⁻¹ • allPortsLiveLaw n := by
  rw [finiteLiveJointLaw,Measure.map_smul _ measurable_fst.aemeasurable,allPortsJointLaw_first]

end WP.V5.Brownian.BC.ChildLaw
