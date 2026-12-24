import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLiouville
import Papers.WP.Proof.Analysis.Cohomology.ActualCompactModelTopStokes
import Papers.WP.Proof.Analysis.Cohomology.ActualRealWedgeDifferential

/-! A primitive of every positive exterior power on a real model chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical


open ContinuousAlternatingMap
namespace Boundary

variable {d : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge

def primitivePower (a : E → Alt d 1) (j : ℕ) (x : E) : Alt d (2*j+1) :=
  W (2*j) 1 (power (extDeriv a x) j) (a x)

theorem diff_power {a : E → Alt d 1} (ha : ContDiff ℝ ∞ a) (j : ℕ) :
    ContDiff ℝ ∞ (fun x => power (extDeriv a x) j) := by
  have h : ContDiff ℝ ∞ (extDeriv a) :=
    (alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp (ha.fderiv_right (by simp))
  induction j with
  | zero => exact contDiff_const
  | succ j ih => exact ((W (2*j) 2).contDiff.comp ih).clm_apply h

theorem diff_primitivePower {a : E → Alt d 1} (ha : ContDiff ℝ ∞ a) (j : ℕ) :
    ContDiff ℝ ∞ (primitivePower a j) := by
  unfold primitivePower
  exact ((W (2*j) 1).contDiff.comp (diff_power ha j)).clm_apply ha

theorem deriv_primitivePower {a : E → Alt d 1} (ha : ContDiff ℝ ∞ a) (j : ℕ) :
    extDeriv (primitivePower a j) = fun x => power (extDeriv a x) (j+1) := by
  suffices h : ∀ j : ℕ, extDeriv (fun x => power (extDeriv a x) j) = 0 →
      extDeriv (primitivePower a j) = fun x => power (extDeriv a x) (j+1) by
    induction j with
    | zero =>
      apply h
      funext x
      apply ContinuousAlternatingMap.ext
      intro v
      simp [power, actualRealContinuousFormOne, extDeriv_constOfIsEmpty,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    | succ j ih =>
      apply h
      rw [← ih]
      exact extDeriv_extDeriv (diff_primitivePower ha j) (by simp)
  intro k h
  funext x
  unfold primitivePower
  rw [actualReal_extDeriv_continuousWedge _ _
    ((diff_power ha k).differentiable (by simp) x) (ha.differentiable (by simp) x), h]
  simp [pow_mul, power]


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
