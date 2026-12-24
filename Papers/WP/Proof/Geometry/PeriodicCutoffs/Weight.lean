import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace WP.V5.Stage1.PeriodicPartition

/-- A genuine smooth period-L partition weight, not a partition property
placed in an interface. Its support fits in [-L,L] when L is positive. -/
def periodWeight (L u : ℝ) : ℝ :=
  Real.smoothTransition (u/L+1) - Real.smoothTransition (u/L)

theorem periodWeight_contDiff (L : ℝ) : ContDiff ℝ ∞ (periodWeight L) :=
  ((Real.smoothTransition.contDiff.comp (contDiff_id.div_const L |>.add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.div_const L)))

theorem periodWeight_bounds (L u : ℝ) : 0 ≤ periodWeight L u ∧ periodWeight L u ≤ 1 := by
  have hmono := Real.smoothTransition.monotone (show u/L ≤ u/L+1 by linarith)
  have hu := Real.smoothTransition.le_one (u/L+1)
  have hl := Real.smoothTransition.nonneg (u/L)
  unfold periodWeight
  constructor <;> linarith

theorem periodWeight_zero_left (L u : ℝ) (hL : 0 < L) (hu : u ≤ -L) :
    periodWeight L u = 0 := by
  have h : u/L ≤ -1 := (div_le_iff₀ hL).mpr (by linarith)
  rw [periodWeight, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem periodWeight_zero_right (L u : ℝ) (hL : 0 < L) (hu : L ≤ u) :
    periodWeight L u = 0 := by
  have h : 1 ≤ u/L := (le_div_iff₀ hL).mpr (by simpa using hu)
  rw [periodWeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le h]
  ring

theorem periodWeight_hasCompactSupport (L : ℝ) (hL : 0 < L) :
    HasCompactSupport (periodWeight L) := by
  have hs : Function.support (periodWeight L) ⊆ Icc (-L) L := by
    intro u hu
    constructor
    · by_contra hn
      exact hu (periodWeight_zero_left L u hL (by linarith))
    · by_contra hn
      exact hu (periodWeight_zero_right L u hL (by linarith))
  exact isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal hs isClosed_Icc)

/-- On a full CLOSED period the two neighboring weights add to one,
including the endpoints. -/
theorem periodWeight_two_terms (L u : ℝ) (hL : 0 < L) (hu : u ∈ Icc 0 L) :
    periodWeight L u + periodWeight L (u-L) = 1 := by
  have hr : (u-L)/L+1 = u/L := by field_simp; ring
  have h0 : (u-L)/L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.2) hL.le
  have h1 : 1 ≤ u/L+1 := by have := div_nonneg hu.1 hL.le; linarith
  simp only [periodWeight, hr, Real.smoothTransition.zero_of_nonpos h0,
    Real.smoothTransition.one_of_one_le h1]
  ring

end WP.V5.Stage1.PeriodicPartition
