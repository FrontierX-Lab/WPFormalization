import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakWedge

/-! A primitive for the difference of two even powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


variable {x : RealModel d} {η : RealModel d → Alt d 1} {Q A : RealModel d → Alt d 2}

theorem Differentials.power_closed (h : Differentials Q 0 x) (j : ℕ) :
    Differentials (fun y => power (Q y) j) 0 x := by
  induction j with
  | zero =>
    have h₀ : extDeriv (fun y => power (Q y) 0) = 0 := by
      funext y
      unfold extDeriv power
      rw [fderiv_const_apply]
      exact map_zero (alternatizeUncurryFinCLM (n := 0) ℝ E ℝ)
    rw [← h₀]
    exact Differentials.smooth contDiff_const
  | succ j ih =>
    have ht := ih.wedge_right h
    refine ht.congr EventuallyEq.rfl ?_
    filter_upwards with y
    simp

def transgress (Q A : Alt d 2) (η : Alt d 1) : (j : ℕ) → Alt d (2 * j + 1)
  | 0 => W 0 1 (power Q 0) η
  | j+1 => W (2 * j + 1) 2 (transgress Q A η j) (Q + A) +
    W (2 * (j + 1)) 1 (power Q (j + 1)) η

theorem Differentials.transgression (h : Differentials Q 0 x)
    (ha : Differentials η A x) (j : ℕ) :
    Differentials (fun y => transgress (Q y) (A y) (η y) j)
      (fun y => power (Q y + A y) (j + 1) - power (Q y) (j + 1)) x := by
  have hs : Differentials (Q + A) 0 x := by
    simpa only [add_zero] using h.add ha.closed
  induction j with
  | zero =>
    refine ((h.power_closed 0).wedge_even ha).congr (EventuallyEq.rfl) ?_
    filter_upwards with y
    simp [power]
  | succ j ih =>
    refine ((ih.wedge_right hs).add ((h.power_closed (j + 1)).wedge_even ha)).congr
      (EventuallyEq.rfl) ?_
    filter_upwards with y
    have hp (b : Alt d 2) : power b (j + 1 + 1) =
        W (2 * j + 1 + 1) 2 (power b (j + 1)) b := rfl
    rw [Pi.add_apply, Pi.add_apply, _root_.map_sub, _root_.sub_apply,
      hp, hp,
      _root_.map_add (W (2 * j + 1 + 1) 2 (power (Q y) (j + 1))), sub_add_eq_sub_sub]
    exact (sub_add_cancel _ _).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
