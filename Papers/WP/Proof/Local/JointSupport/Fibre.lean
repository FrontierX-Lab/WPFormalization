import Papers.WP.Proof.Local.JointSupport.Observable

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.JointSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.WordLines

def coordinateDirichletSet : Set FrameParameter :=
  {p | p.2.1 ∈ dirichletDomain p.1.val}

theorem measurableSet_coordinateDirichletSet : MeasurableSet coordinateDirichletSet := by
  change MeasurableSet ((fun p : FrameParameter => (p.1.val,p.2)) ⁻¹'
    {q : SurfaceGroup × (ℍ × ℝ) | q.2.1 ∈ dirichletDomain q.1})
  exact SamplingFamily.measurableSet_coordinateDirichlet.preimage
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

/-- Non-normalized actual Dirichlet-area × uniform-angle support factorial
fibre. The complete quotient may have infinite area: no inverse-area factor
or finite-area complete model is inserted. Arbitrary Borel frame-coordinate
tests are retained; descent to an intrinsic frame quotient requires the
usual actual invariance and is not presumed here. -/
def supportCoordinateFibre (R : ℝ) (j : ℕ)
    (test : FrameParameter × (Fin j → PSL2) → ℝ≥0∞) (Gamma : CoreGroup) : ℝ≥0∞ :=
  ∫⁻ p : ℍ × ℝ, coordinateDirichletSet.indicator (supportTupleValue R j test) (Gamma,p)
    ∂((volume : Measure ℍ).prod rotationAngleLaw)

/-- FULL joint measurability of the literal support factorial fibre. The
test is an arbitrary nonnegative Borel function of the actual group, frame
coordinates and actual ordered tuple; no expectation/bound/law is assumed. -/
theorem measurable_supportCoordinateFibre (R : ℝ) (j : ℕ)
    (test : FrameParameter × (Fin j → PSL2) → ℝ≥0∞) (htest : Measurable test) :
    Measurable (supportCoordinateFibre R j test) := by
  let := rotationAngleLaw_isProbability
  unfold supportCoordinateFibre
  apply Measurable.lintegral_prod_right
  exact (measurable_supportTupleValue R j test htest).indicator measurableSet_coordinateDirichletSet

end WP.V5.Local.JointSupport
