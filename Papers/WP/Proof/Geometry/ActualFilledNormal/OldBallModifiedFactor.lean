import Papers.WP.Proof.Geometry.ActualFilledNormal.OldBallCapFactor
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldBallGroupFactors
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.FiniteAgreement

/-! The full original modified coefficient on old points is observed in an
old rooted ambient ball with a quarter unit of slack. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.CuspRelative
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.GlobalCollarFactor

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance modFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance modFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance modSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance modSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- The physical fill-cap multiplier agrees at corresponding original
old points as soon as the true marked parabolics fit inside the cutoff. -/
theorem old_capFactor_eq_of_local_lift
    (E : ℍ ≃ᵢ ℍ) (o : ℍ) (s : ℝ)
    (hFwd : ∀ a : C.lift.group, dist (a • o) o < s →
      ∃ b : D.lift.group, ∀ z : ℍ, E (a • z) = b • E z)
    (hBack : ∀ b : D.lift.group, dist (b • E o) (E o) < s →
      ∃ a : C.lift.group, ∀ z : ℍ, E (a • z) = b • E z)
    (z : ℍ) (hBudget : 2 * dist z o + 2*normInnerCut < s) :
    capFactor C (OrbitSurface.projection C.lift.group z) =
      capFactor D (OrbitSurface.projection D.lift.group (E z)) := by
  rw [← groupCapFactor_eq_capFactor C, ← groupCapFactor_eq_capFactor D]
  exact old_groupCapFactor_eq_of_local_lift C.lift.group D.lift.group E o s hFwd hBack z hBudget

/-- The original old rooted ball determines the full same-point smooth
cap-plus-collar metric multiplier on a concentric old window. -/
theorem old_rooted_ball_recovers_oldModifiedFactor {o p : ℍ} {r : ℝ} (hr : 0 < r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hF : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le) :
    ∃ E : ℍ ≃ᵢ ℍ, E o = p ∧
      (∀ z : ball o r, OrbitSurface.projection D.lift.group (E z.val) =
        quotientBallRead C.lift.group D.lift.group F z) ∧
      ∀ z : ℍ, dist z o + 1/4 ≤ r →
        oldModifiedFactor C (OrbitSurface.projection C.lift.group z) =
          oldModifiedFactor D (OrbitSurface.projection D.lift.group (E z)) := by
  obtain ⟨E,hE,hLift,hFactor⟩ :=
    old_rooted_ball_recovers_groupModifiedOldFactor C.lift.group D.lift.group hr F hF
  refine ⟨E,hE,hLift,fun z hz => ?_⟩
  rw [← groupModifiedOldFactor_eq_oldModifiedFactor C, ← groupModifiedOldFactor_eq_oldModifiedFactor D]
  exact hFactor z hz

end WP.V5.Spectral.CuspRelative
