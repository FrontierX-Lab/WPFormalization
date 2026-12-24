import Papers.WP.Proof.Local.SupportFibreConjugacy.Components

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Local.SupportFibreConjugacy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.JointSupport WP.V5.Local.WordLines WP.V5.Local.Factorial

/-- The same actual support event in arbitrary PSL frame coordinates. -/
def rawTupleSet (Gamma : SurfaceGroup) (h : PSL2) (j : ℕ) : Set (Fin j → PSL2) :=
  {t | (∀ i, backTuple h t i ∈ Gamma.val.group) ∧
    componentCoreFull Gamma (TupleAnnular.shortBasedWords (backTuple h t))}

/-- The literal already-fixed finite configuration factorial integral. -/
def rawTupleValue (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (h : PSL2) : ℝ≥0∞ :=
  ∫⁻ t, (rawTupleSet Gamma h j).indicator f t ∂factorialKernel j (framedConfiguration Gamma R h)

theorem rawTupleSet_conjugacy (Gamma Delta : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.group)
    (h : PSL2) (j : ℕ) : rawTupleSet Delta (C*h) j=rawTupleSet Gamma h j := by
  ext t
  change ((∀ i, backTuple (C*h) t i ∈ Delta.val.group) ∧ _) ↔ _
  rw [backTuple_conjugacy]
  simp_rw [conjugate_mem_iff Gamma Delta C hC]
  rw [componentCoreFull_conjugacy Gamma Delta C hC]
  rfl

/-- Representative independence of the ACTUAL support factorial observable:
no chosen support assignment, window change, or extra tuple condition. -/
theorem rawTupleValue_conjugacy (Gamma Delta : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Delta.val.group)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (h : PSL2) :
    rawTupleValue Delta R j f (C*h)=rawTupleValue Gamma R j f h := by
  unfold rawTupleValue
  rw [framedConfiguration_conjugacy Gamma Delta C hC,
    rawTupleSet_conjugacy Gamma Delta C hC]

/-- At the original modelFrame coordinates this is definitionally the
joint-support observable; only tuple-only tests are asserted to descend. -/
theorem rawTupleValue_modelFrame (Gamma : CoreGroup) (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (p : ℍ × ℝ) :
    rawTupleValue Gamma.val R j f (modelFrame p)=
      supportTupleValue R j (fun q => f q.2) (Gamma,p) := rfl

/-- Joint Borel support event for raw PSL frames, with the SAME group and
arbitrary tuple, proved from the actual full-support family theorem. -/
theorem measurableSet_rawTupleRelation (j : ℕ) :
    MeasurableSet {p : (CoreGroup × PSL2) × (Fin j → PSL2) | p.2 ∈ rawTupleSet p.1.1.val p.1.2 j} := by
  have hh : Measurable (fun p : (CoreGroup × PSL2) × (Fin j → PSL2) => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hb : Measurable (fun p : (CoreGroup × PSL2) × (Fin j → PSL2) => backTuple p.1.2 p.2) := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun p : (CoreGroup × PSL2) × (Fin j → PSL2) => p.1.2*p.2 i*p.1.2⁻¹)
    exact (hh.mul ((measurable_pi_apply i).comp measurable_snd)).mul hh.inv
  change MeasurableSet ((fun p : (CoreGroup × PSL2) × (Fin j → PSL2) =>
    (p.1.1,backTuple p.1.2 p.2)) ⁻¹'
    {q : CoreGroup × (Fin j → PSL2) | (∀ i, q.2 i ∈ q.1.val.val.group) ∧
      componentCoreFull q.1.val (TupleAnnular.shortBasedWords q.2)})
  exact (measurableSet_actual_group_tuple_fullSupport j).preimage
    ((measurable_fst.comp measurable_fst).prodMk hb)

theorem measurable_rawConfiguration (R : ℝ) :
    Measurable (fun p : CoreGroup × PSL2 => framedConfiguration p.1.val R p.2) := by
  change Measurable ((fun q : SurfaceGroup × PSL2 => framedConfiguration q.1 R q.2) ∘
    (fun p : CoreGroup × PSL2 => (p.1.val,p.2)))
  exact (SamplingFamily.measurable_framedConfiguration R).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

def rawFactorialKernel (R : ℝ) (j : ℕ) : Kernel (CoreGroup × PSL2) (Fin j → PSL2) :=
  (factorialKernel j).comap (fun p : CoreGroup × PSL2 => framedConfiguration p.1.val R p.2)
    (measurable_rawConfiguration R)

instance rawFactorialKernel_sfinite (R : ℝ) (j : ℕ) : IsSFiniteKernel (rawFactorialKernel R j) := by
  unfold rawFactorialKernel
  infer_instance

/-- Actual joint group/frame observable is Borel; no native-coordinate
selector or quotient measurable-family field is assumed. -/
theorem measurable_rawTupleValue (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun p : CoreGroup × PSL2 => rawTupleValue p.1.val R j f p.2) := by
  have hm := (hf.comp measurable_snd).indicator (measurableSet_rawTupleRelation j)
  change Measurable (fun p => ∫⁻ t, _ ∂rawFactorialKernel R j p)
  apply Measurable.lintegral_kernel_prod_right
  exact hm

end WP.V5.Local.SupportFibreConjugacy
