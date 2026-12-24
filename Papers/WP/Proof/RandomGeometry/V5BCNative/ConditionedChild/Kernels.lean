import Papers.WP.Proof.RandomGeometry.V5BCNative.ConditionedChild.LargeChildSlice

/-! Literal Giry kernel for resampling the remaining actual child from its
exact size n-M. No new coupling or convergence field is supplied. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.ChildLaw
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

def remainingChildKernel (n : ℕ) : Kernel CompleteDecoration FiniteTree where
  toFun d := conditionedChild (n-completeSideMass d)
  measurable' := (measurable_of_countable conditionedChild).comp
    (measurable_const.sub measurable_completeSideMass)

instance remainingChildKernel_finite (n : ℕ) : IsFiniteKernel (remainingChildKernel n) := by
  constructor
  refine ⟨1,by norm_num,?_⟩
  intro d
  change conditionedChild (n-completeSideMass d) univ ≤ 1
  by_cases h : n-completeSideMass d = 0
  · rw [h,conditionedChild_zero]
    simp
  · letI := conditionedChild_probability (n-completeSideMass d) (Nat.pos_of_ne_zero h)
    exact (measure_univ : conditionedChild (n-completeSideMass d) univ = 1).le

abbrev LiveComplete (n : ℕ) := {d : CompleteDecoration // n/2 < n-completeSideMass d}

def liveRemainingChildKernel (n : ℕ) : Kernel (LiveComplete n) FiniteTree where
  toFun d := remainingChildKernel n d.val
  measurable' := (remainingChildKernel n).measurable.comp measurable_subtype_coe

instance liveRemainingChildKernel_markov (n : ℕ) : IsMarkovKernel (liveRemainingChildKernel n) := by
  constructor
  intro d
  change IsProbabilityMeasure (conditionedChild (n-completeSideMass d.val))
  exact conditionedChild_probability _ (by have := d.property; omega)

theorem liveRemainingChildKernel_eq (n : ℕ) (d : LiveComplete n) :
    liveRemainingChildKernel n d = fixedSizeTreeMeasure (Real.pi/2) (n-completeSideMass d.val) := by
  exact conditionedChild_eq_fixedSize _ (by have := d.property; omega)

def retainedChildKernel (n : ℕ) : Kernel CompleteDecoration (CompleteDecoration × FiniteTree) :=
  Kernel.id ×ₖ remainingChildKernel n

theorem retainedChildKernel_apply (n : ℕ) (d : CompleteDecoration)
    (A : Set (CompleteDecoration × FiniteTree)) (hA : MeasurableSet A) :
    retainedChildKernel n d A = remainingChildKernel n d ((fun t => (d,t)) ⁻¹' A) :=
  Kernel.id_prod_apply' (remainingChildKernel n) d hA

end WP.V5.Brownian.BC.ChildLaw
