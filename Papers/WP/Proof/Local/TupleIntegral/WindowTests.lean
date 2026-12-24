import Papers.WP.Proof.Local.TupleIntegral.PrelimitIdentity

/-! The source allows every bounded Borel test on the ACTUAL K_R^j,
not merely restrictions of a preselected class of continuous/global tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.TupleIntegral
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.Factorial.InversionProof

def tupleWindow (R : ℝ) (j : ℕ) : Set (Fin j → PSL2) := {a | ∀ i, a i ∈ window R}
abbrev WindowTuple (R : ℝ) (j : ℕ) := ↥(tupleWindow R j)

theorem continuous_displacement : Continuous displacement := by
  exact continuous_const.dist (continuous_id.smul continuous_const)

theorem measurableSet_window (R : ℝ) : MeasurableSet (window R) :=
  (isClosed_le continuous_displacement continuous_const).measurableSet

theorem measurableSet_tupleWindow (R : ℝ) (j : ℕ) : MeasurableSet (tupleWindow R j) := by
  change MeasurableSet {a : Fin j → PSL2 | ∀ i, a i ∈ window R}
  have he : {a : Fin j → PSL2 | ∀ i, a i ∈ window R} =
      ⋂ i : Fin j, (fun a : Fin j → PSL2 => a i) ⁻¹' window R := by ext a; simp
  rw [he]
  exact MeasurableSet.iInter fun i : Fin j =>
    (measurableSet_window R).preimage (measurable_pi_apply i)

def extendWindowTest {R : ℝ} {j : ℕ} (f : WindowTuple R j → ℝ) : (Fin j → PSL2) → ℝ :=
  fun a => if ha : a ∈ tupleWindow R j then f ⟨a, ha⟩ else 0

theorem measurable_extendWindowTest {R : ℝ} {j : ℕ} (f : WindowTuple R j → ℝ)
    (hf : Measurable f) : Measurable (extendWindowTest f) := by
  exact hf.dite measurable_const (measurableSet_tupleWindow R j)

@[simp] theorem extendWindowTest_apply {R : ℝ} {j : ℕ} (f : WindowTuple R j → ℝ)
    (a : WindowTuple R j) : extendWindowTest f a.val = f a := by
  simp [extendWindowTest, a.property]

theorem extendWindowTest_bound {R : ℝ} {j : ℕ} (f : WindowTuple R j → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ a, ‖f a‖ ≤ C) (a : Fin j → PSL2) :
    ‖extendWindowTest f a‖ ≤ C := by
  unfold extendWindowTest
  split_ifs with ha
  · exact hf ⟨a, ha⟩
  · simpa only [norm_zero] using hC

theorem mem_frameConfiguration_window (Gamma : SurfaceGroup) (R : ℝ)
    (fr : FrameBundle Gamma) (a : PSL2)
    (ha : a ∈ (frameConfiguration Gamma R fr).atoms) : a ∈ window R := by
  revert ha
  refine Quotient.inductionOn fr ?_
  intro h ha
  exact ((mem_primitiveConfigurationExact (reframedSurface Gamma h) R a).mp ha).2

/-- An actual distinct ordered primitive tuple, viewed in the source test's
literal K_R^j domain. No extra injectivity is imposed on arbitrary test input. -/
def orderedTupleInWindow (Gamma : SurfaceGroup) (R : ℝ) (fr : FrameBundle Gamma)
    (j : ℕ) (t : OrderedTuple (frameConfiguration Gamma R fr).atoms j) : WindowTuple R j :=
  ⟨fun i => (t.val i).val, fun i => mem_frameConfiguration_window Gamma R fr _ (t.val i).property⟩

end WP.V5.Local.TupleIntegral
