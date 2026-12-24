import Papers.WP.Proof.Local.TupleAnnular.CyclicConfiguration

/-! Exact vanishing of actual cyclic-cover tuple statistics above order two.
The quotient can have infinite area. This proves the j>2 clause only; it does
not assert the j=1,2 area bound, cusp multiplicity or a waist/cusp unfolding. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Local.TupleAnnular
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.TupleIntegral WP.V5.Local.Factorial.InversionProof

/-- Actual tuple frame integral on the genuine quotient of a cyclic surface
group. No finite-area probability normalization is made. The source's simple
hyperbolic and parabolic cyclic covers are both instances of this formula. -/
def cyclicFrameStatistic (Gamma : SurfaceGroup) (R : ℝ) (j : ℕ)
    (f : WindowTuple R j → ℝ) : ℝ :=
  ∫ fr : FrameBundle Gamma,
    ∑ t : OrderedTuple (frameConfiguration Gamma R fr).atoms j,
      f (orderedTupleInWindow Gamma R fr j t) ∂frameMeasure Gamma

theorem cyclic_ordered_tuple_sum_eq_zero (Gamma : SurfaceGroup) (R : ℝ)
    (c : PSL2) (hGamma : Gamma.val.group = Subgroup.zpowers c)
    (fr : FrameBundle Gamma) (j : ℕ) (hj : 2 < j) (f : WindowTuple R j → ℝ) :
    (∑ t : OrderedTuple (frameConfiguration Gamma R fr).atoms j,
      f (orderedTupleInWindow Gamma R fr j t)) = 0 := by
  have he := integral_orderedFactorialMeasure (frameConfiguration Gamma R fr) j
    (extendWindowTest f)
  rw [cyclic_orderedFactorialMeasure_eq_zero Gamma R c hGamma fr j hj,
    integral_zero_measure] at he
  simpa only [extendWindowTest_orderedTuple] using he.symm

/-- Source annular vanishing, for actual hyperbolic OR parabolic cyclic
quotients, uniformly in every Borel/window test. Boundedness and measurability
are unnecessary because the finite tuple sum is identically zero. -/
theorem cyclicFrameStatistic_eq_zero (Gamma : SurfaceGroup) (R : ℝ)
    (c : PSL2) (hGamma : Gamma.val.group = Subgroup.zpowers c)
    (j : ℕ) (hj : 2 < j) (f : WindowTuple R j → ℝ) :
    cyclicFrameStatistic Gamma R j f = 0 := by
  unfold cyclicFrameStatistic
  simp_rw [cyclic_ordered_tuple_sum_eq_zero Gamma R c hGamma _ j hj]
  exact integral_zero _ _

end WP.V5.Local.TupleAnnular
