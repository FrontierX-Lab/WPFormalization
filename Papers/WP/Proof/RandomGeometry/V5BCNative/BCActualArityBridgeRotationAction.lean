import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeCyclicInvariance

/-! The actual circular rotation acts additively and transports the unique minimum root. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Path := C(Time, ℝ)
private abbrev Circle := AddCircle (1 : ℝ)
private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
private def t₀ : Time := ⟨0, le_rfl, zero_le_one⟩
private def t₁ : Time := ⟨1, zero_le_one, le_rfl⟩

/-- After a rotation, the original periodic path is shifted and based at the new origin. -/
theorem actualArityBridgePeriodic_rotation (x : Path) (u v : Circle) :
    actualArityBridgePeriodic (actualArityBridgeCircularRotation x u) v =
      actualArityBridgePeriodic x (u + v) - actualArityBridgePeriodic x u := by
  let Y := actualArityBridgeCircularRotation x u
  let a := AddCircle.equivIco (1 : ℝ) 0 v
  let t : Time := ⟨a, a.2.1, by simpa only [zero_add] using a.2.2.le⟩
  have ht : ((t : ℝ) : Circle) = v := AddCircle.coe_equivIco
  have hEnd : Y t₀ = 0 ∧ Y t₁ = 0 := actualArityBridgeCircularRotation_endpoints x u
  calc
    _ = actualArityBridgePeriodic Y (t : ℝ) := congrArg _ ht.symm
    _ = Y t := by
      rw [actualArityBridgePeriodic_apply]
      change Y t - ((1 - (t : ℝ)) * Y t₀ + (t : ℝ) * Y t₁) = Y t
      simp [hEnd.1, hEnd.2]
    _ = _ := by
      change actualArityBridgePeriodic x (u + ((t : ℝ) : Circle)) -
        actualArityBridgePeriodic x u = _
      rw [ht]

/-- Successive genuine cyclic rerootings add their circle starts. -/
theorem actualArityBridgeCircularRotation_add (x : Path) (u v : Circle) :
    actualArityBridgeCircularRotation (actualArityBridgeCircularRotation x u) v =
      actualArityBridgeCircularRotation x (u + v) := by
  ext t
  change actualArityBridgePeriodic (actualArityBridgeCircularRotation x u) (v + (t : ℝ)) -
    actualArityBridgePeriodic (actualArityBridgeCircularRotation x u) v =
      actualArityBridgePeriodic x (u + v + (t : ℝ)) - actualArityBridgePeriodic x (u + v)
  rw [actualArityBridgePeriodic_rotation, actualArityBridgePeriodic_rotation, ← add_assoc]
  ring

/-- Under circular rotation, the actual unique minimum shifts by the opposite circle increment. -/
theorem actualArityBridgeCircularMinimum_rotate (x : Path) (u : Circle)
    (hx : actualArityBridgeUniqueArgmin x) :
    actualArityBridgeCircularMinimum (actualArityBridgeCircularRotation x u) =
      actualArityBridgeCircularMinimum x - u := by
  let Y := actualArityBridgeCircularRotation x u
  let m := actualArityBridgeCircularMinimum Y
  let a := actualArityBridgeCircularMinimum x
  have hLift (v : Circle) :
      actualArityBridgePeriodic x (u + m) ≤ actualArityBridgePeriodic x v := by
    have h := actualArityBridgeCircularMinimum_minimizes Y (v - u)
    change actualArityBridgePeriodic Y m ≤ actualArityBridgePeriodic Y (v - u) at h
    rw [actualArityBridgePeriodic_rotation, actualArityBridgePeriodic_rotation,
      show u + (v - u) = v by abel] at h
    linarith
  have hm := (actualArityBridgeCircularGap_eq_zero_iff x (u + m)).2 hLift
  have ha := (actualArityBridgeCircularGap_eq_zero_iff x a).2
    (actualArityBridgeCircularMinimum_minimizes x)
  have he := hx (u + m) a hm ha
  change m = a - u
  rw [← he]
  abel

/-- Applying the actual minimum rotation after a fixed rotation gives the same rooted path
on the unique-minimum event. -/
theorem actualArityBridgeAtMinimumRotation_rotate (x : Path) (u : Circle)
    (hx : actualArityBridgeUniqueArgmin x) :
    actualArityBridgeCircularRotation (actualArityBridgeCircularRotation x u)
      (actualArityBridgeCircularMinimum (actualArityBridgeCircularRotation x u)) =
      actualArityBridgeCircularRotation x (actualArityBridgeCircularMinimum x) := by
  rw [actualArityBridgeCircularMinimum_rotate x u hx, actualArityBridgeCircularRotation_add]
  congr 1
  abel

end WP.V5.Brownian.BC.OrdinaryOffspring
