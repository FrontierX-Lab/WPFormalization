import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarRootedClockOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeCircularMinimumSelector

/-! The original compact scalar bridge, on its physical unit clock, and the exact
agreement of its circular rotation with the original shifted clock. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped NNReal

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Time := Icc (0 : ℝ) 1
private abbrev Circle := AddCircle (1 : ℝ)

private abbrev zeroTime : Time := ⟨0, le_rfl, zero_le_one⟩
private abbrev oneTime : Time := ⟨1, zero_le_one, le_rfl⟩

/-- The actual physical unit clock represented in the original compact time domain. -/
def originalScalarUnitTime (T : ℝ≥0) (hT : T = 1) : C(Time, Iic T) :=
  ⟨fun u => ⟨u.val.toNNReal, by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ u.2.1, hT, NNReal.coe_one]
    exact u.2.2⟩, by fun_prop⟩

/-- Read the original compact scalar path on the exact physical unit interval. -/
def originalScalarUnitPath (T : ℝ≥0) (hT : T = 1)
    (p : C(Iic T, ℝ)) : C(Time, ℝ) :=
  p.comp (originalScalarUnitTime T hT)

theorem measurable_originalScalarUnitPath (T : ℝ≥0) (hT : T = 1) :
    Measurable (originalScalarUnitPath T hT) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval (originalScalarUnitTime T hT u)

private theorem originalArityBridgePeriodic_closed_apply (p : C(Time, ℝ))
    (h0 : p zeroTime = 0) (h1 : p oneTime = 0) (t : Time) :
    actualArityBridgePeriodic p (t.val : Circle) = p t := by
  rw [actualArityBridgePeriodic_apply]
  change p t - ((1 - t.val) * p zeroTime + t.val * p oneTime) = p t
  rw [h0, h1, mul_zero, mul_zero, add_zero, sub_zero]

theorem originalClockRotate_coe_circle (a x : ℝ) :
    (originalClockRotate a x : Circle) = (x : Circle) - (a : Circle) := by
  unfold originalClockRotate
  split
  · exact AddCircle.coe_sub 1 x a
  · rw [show x + 1 - a = x - a + 1 by ring, AddCircle.coe_add_period, AddCircle.coe_sub]

/-- Evaluating the genuinely rotated continuous scalar bridge at the physically
rotated coordinate returns the original height with the true origin value subtracted. -/
theorem actualArityBridgeCircularRotation_originalClockRotate (p : C(Time, ℝ))
    (h0 : p zeroTime = 0) (h1 : p oneTime = 0)
    (a x : Time) (ha : a.val < 1) (hx : x.val < 1) :
    let u : Time := ⟨originalClockRotate a.val x.val,
      (originalClockRotate_mem_unit ⟨a.2.1, ha⟩ ⟨x.2.1, hx⟩).1,
      (originalClockRotate_mem_unit ⟨a.2.1, ha⟩ ⟨x.2.1, hx⟩).2.le⟩
    actualArityBridgeCircularRotation p (a.val : Circle) u = p x - p a := by
  intro u
  change actualArityBridgePeriodic p ((a.val : Circle) + (u.val : Circle)) -
    actualArityBridgePeriodic p (a.val : Circle) = _
  have hu : (u.val : Circle) = (x.val : Circle) - (a.val : Circle) :=
    originalClockRotate_coe_circle a.val x.val
  rw [hu, add_sub_cancel, originalArityBridgePeriodic_closed_apply p h0 h1 x,
    originalArityBridgePeriodic_closed_apply p h0 h1 a]

/-- The actual circular minimum represented in the half-open physical unit clock. -/
def originalScalarUnitMinimumTime (p : C(Time, ℝ)) : Time :=
  let r := AddCircle.equivIco (1 : ℝ) 0 (actualArityBridgeCircularMinimum p)
  ⟨r.val, r.2.1, by simpa only [zero_add] using r.2.2.le⟩

theorem originalScalarUnitMinimumTime_lt_one (p : C(Time, ℝ)) :
    (originalScalarUnitMinimumTime p).val < 1 := by
  unfold originalScalarUnitMinimumTime
  simpa only [zero_add] using (AddCircle.equivIco (1 : ℝ) 0
    (actualArityBridgeCircularMinimum p)).2.2

theorem originalScalarUnitMinimumTime_coe_circle (p : C(Time, ℝ)) :
    ((originalScalarUnitMinimumTime p).val : Circle) = actualArityBridgeCircularMinimum p := by
  change (((AddCircle.equivIco (1 : ℝ) 0
    (actualArityBridgeCircularMinimum p)).val : ℝ) : Circle) = actualArityBridgeCircularMinimum p
  exact AddCircle.coe_equivIco

/-- On a genuinely closed bridge, the original circular minimum time minimizes the
unaltered physical height over the whole original interval. -/
theorem originalScalarUnitMinimumTime_minimizes (p : C(Time, ℝ))
    (h0 : p zeroTime = 0) (h1 : p oneTime = 0) (t : Time) :
    p (originalScalarUnitMinimumTime p) ≤ p t := by
  rw [← originalArityBridgePeriodic_closed_apply p h0 h1 (originalScalarUnitMinimumTime p),
    ← originalArityBridgePeriodic_closed_apply p h0 h1 t, originalScalarUnitMinimumTime_coe_circle]
  exact actualArityBridgeCircularMinimum_minimizes p _

end WP.V5.Brownian.MeasuredReroot
