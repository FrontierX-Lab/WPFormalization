import Papers.WP.Proof.Local.JointSupport.Kernel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.JointSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.WordLines WP.V5.Local.WordGraphBorel

abbrev FrameParameter := CoreGroup × (ℍ × ℝ)

def backTuple {j : ℕ} (h : PSL2) (t : Fin j → PSL2) : Fin j → PSL2 :=
  fun i => h*t i*h⁻¹

/-- Support is tested in the SAME actual intrinsic group after undoing the
actual frame read. Membership guards are literal, and vanish outside that
group; no arbitrary tuple-support assignment is used. -/
def supportTupleSet (j : ℕ) : Set (FrameParameter × (Fin j → PSL2)) :=
  {p | (∀ i, backTuple (modelFrame p.1.2) p.2 i ∈ p.1.1.val.val.group) ∧
    componentCoreFull p.1.1.val (TupleAnnular.shortBasedWords (backTuple (modelFrame p.1.2) p.2))}

theorem measurable_backTuple (j : ℕ) :
    Measurable (fun p : FrameParameter × (Fin j → PSL2) => backTuple (modelFrame p.1.2) p.2) := by
  have hh : Measurable (fun p : FrameParameter × (Fin j → PSL2) => modelFrame p.1.2) :=
    continuous_modelFrame.measurable.comp (measurable_snd.comp measurable_fst)
  exact measurable_pi_iff.mpr fun i => (hh.mul ((measurable_pi_apply i).comp measurable_snd)).mul hh.inv

theorem measurableSet_supportTupleSet (j : ℕ) : MeasurableSet (supportTupleSet j) := by
  change MeasurableSet ((fun p : FrameParameter × (Fin j → PSL2) =>
    (p.1.1,backTuple (modelFrame p.1.2) p.2)) ⁻¹'
    {q : CoreGroup × (Fin j → PSL2) | (∀ i, q.2 i ∈ q.1.val.val.group) ∧
      componentCoreFull q.1.val (TupleAnnular.shortBasedWords q.2)})
  exact (measurableSet_actual_group_tuple_fullSupport j).preimage
    ((measurable_fst.comp measurable_fst).prodMk (measurable_backTuple j))

theorem measurable_windowConfiguration (R : ℝ) :
    Measurable (fun p : FrameParameter => framedConfiguration p.1.val R (modelFrame p.2)) := by
  change Measurable ((fun q : SurfaceGroup × (ℍ × ℝ) => framedConfiguration q.1 R (modelFrame q.2)) ∘
    (fun p : FrameParameter => (p.1.val,p.2)))
  exact (SamplingFamily.measurable_coordinateConfiguration R).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

def windowFactorialKernel (R : ℝ) (j : ℕ) : Kernel FrameParameter (Fin j → PSL2) :=
  (factorialKernel j).comap
    (fun p => framedConfiguration p.1.val R (modelFrame p.2)) (measurable_windowConfiguration R)

instance windowFactorialKernel_sfinite (R : ℝ) (j : ℕ) : IsSFiniteKernel (windowFactorialKernel R j) := by
  unfold windowFactorialKernel
  infer_instance

/-- Actual support-restricted factorial integral of an arbitrary Borel
coordinate/frame tuple test. No integrability, probability normalization or
statistical identity is built into its definition. -/
def supportTupleValue (R : ℝ) (j : ℕ)
    (test : FrameParameter × (Fin j → PSL2) → ℝ≥0∞) (p : FrameParameter) : ℝ≥0∞ :=
  ∫⁻ t, (supportTupleSet j).indicator test (p,t) ∂windowFactorialKernel R j p

theorem measurable_supportTupleValue (R : ℝ) (j : ℕ)
    (test : FrameParameter × (Fin j → PSL2) → ℝ≥0∞) (htest : Measurable test) :
    Measurable (supportTupleValue R j test) := by
  have hm := htest.indicator (measurableSet_supportTupleSet j)
  unfold supportTupleValue
  apply Measurable.lintegral_kernel_prod_right
  exact hm

end WP.V5.Local.JointSupport
