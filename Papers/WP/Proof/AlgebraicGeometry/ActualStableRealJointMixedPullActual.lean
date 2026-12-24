import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMixedPullPairing

/-! The string and dilaton formulas for every stable pullback of the logarithmic class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

open Forget.Descent WP.External.TopPairing
open Collision (prepend lower stable_succ string_algebra dilaton_algebra)


variable {g n : ℕ} (hr : 2 < 2 * g + n)

def actualPull (p m : ℕ) (d : Fin n → ℕ) : ℝ :=
  let h := stable_succ hr
  actualIntegral h (@mixedPull n p m d _ (ring h) (kappa₁ h) (marked h))

open Drop
attribute [local instance] finiteType

theorem actualPull_string (m : ℕ) (d : Fin n → ℕ) :
    actualPull hr 0 m d =
      ∑ i, if d i = 0 then 0 else actualMixed hr m (lower d i) := by
  rw [actualPull,actual_pairing _ (arrows hr) (atlas (stable_succ hr)) (cover hr)
    (sourceLog hr) (sourceConnections hr) _ (mixedPull_natural _ _ _)]
  simp_rw [actualMixed_atlas hr (comparisons hr) (atlas hr) (baseCover hr)
    (logarithmicConnection hr) (connections hr)]
  exact pull_string_pairing (markedProjection hr) (baseCover hr) (cover hr)
    (connections hr) (sourceConnections hr) (logarithmicConnection hr) (sourceLog hr)
    (divisors hr (alongZeros hr)) hr (logarithmic_pull hr) m d (exceptional_degree hr)

theorem actualPull_dilaton (m : ℕ) (d : Fin n → ℕ) :
    actualPull hr 1 m d =
      (2 * (g : ℝ) - 2 + n) * actualMixed hr m d := by
  rw [actualPull,actual_pairing _ (arrows hr) (atlas (stable_succ hr)) (cover hr)
    (sourceLog hr) (sourceConnections hr) _ (mixedPull_natural _ _ _),
    actualMixed_atlas hr (comparisons hr) (atlas hr) (baseCover hr)
    (logarithmicConnection hr) (connections hr)]
  exact pull_dilaton_pairing (markedProjection hr) (baseCover hr) (cover hr)
    (connections hr) (sourceConnections hr) (logarithmicConnection hr) (sourceLog hr)
    (divisors hr (alongZeros hr)) hr (logarithmic_pull hr) m d (fresh_degree hr)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
