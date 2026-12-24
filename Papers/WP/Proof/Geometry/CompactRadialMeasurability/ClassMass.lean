import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! Radial mass is defined on the actual whole-space compact GHP quotient,
with the original finite measure and independently marked root. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.RadialClass

theorem measured_isometry_closedBall_mass (X Y : CompactPointedMeasured)
    (h : RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) (r : ℝ) :
    X.measure (closedBall X.root r) = Y.measure (closedBall Y.root r) := by
  obtain ⟨e, he, hm⟩ := h
  have hp : e ⁻¹' closedBall Y.root r = closedBall X.root r := by
    rw [e.preimage_closedBall, ← he, e.symm_apply_apply]
  rw [← hm, Measure.map_apply e.continuous.measurable isClosed_closedBall.measurableSet, hp]

def closedBallMass (x : CompactGHP) (r : ℝ) : ℝ≥0∞ :=
  Quot.lift (fun X : CompactPointedMeasured => X.measure (closedBall X.root r))
    (fun X Y h => measured_isometry_closedBall_mass X Y h r) x

@[simp] theorem closedBallMass_mk (X : CompactPointedMeasured) (r : ℝ) :
    closedBallMass (toCompactGHP X) r = X.measure (closedBall X.root r) := rfl

theorem closedBallMass_ne_top (x : CompactGHP) (r : ℝ) : closedBallMass x r ≠ ∞ := by
  induction x using Quot.ind with | mk X => exact measure_ne_top X.measure _

theorem closedBallMass_mono (x : CompactGHP) : Monotone (closedBallMass x) := by
  induction x using Quot.ind with
  | mk X => exact fun _ _ h => measure_mono (closedBall_subset_closedBall h)

theorem measured_isometry_ball_mass (X Y : CompactPointedMeasured)
    (h : RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) (r : ℝ) :
    X.measure (ball X.root r) = Y.measure (ball Y.root r) := by
  obtain ⟨e, he, hm⟩ := h
  have hp : e ⁻¹' ball Y.root r = ball X.root r := by
    rw [e.preimage_ball, ← he, e.symm_apply_apply]
  rw [← hm, Measure.map_apply e.continuous.measurable isOpen_ball.measurableSet, hp]

def openBallMass (x : CompactGHP) (r : ℝ) : ℝ≥0∞ :=
  Quot.lift (fun X : CompactPointedMeasured => X.measure (ball X.root r))
    (fun X Y h => measured_isometry_ball_mass X Y h r) x

def sphereMass (x : CompactGHP) (r : ℝ) : ℝ≥0∞ := closedBallMass x r - openBallMass x r

@[simp] theorem sphereMass_mk (X : CompactPointedMeasured) (r : ℝ) :
    sphereMass (toCompactGHP X) r = X.measure (sphere X.root r) := by
  change X.measure (closedBall X.root r) - X.measure (ball X.root r) = _
  rw [← measure_sdiff ball_subset_closedBall isOpen_ball.nullMeasurableSet (measure_ne_top X.measure _)]
  congr 1
  ext z
  simp only [mem_sdiff, mem_closedBall, mem_ball, not_lt, mem_sphere]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le,h.ge⟩⟩

theorem sphereMass_nonzero_countable (x : CompactGHP) : {r : ℝ | sphereMass x r ≠ 0}.Countable := by
  induction x using Quot.ind with
  | mk X =>
    have hc := Measure.countable_meas_level_set_pos (μ := X.measure)
      (g := fun z : X => dist z X.root) (by fun_prop)
    change {r : ℝ | sphereMass (toCompactGHP X) r ≠ 0}.Countable
    simpa only [sphereMass_mk, ne_eq, ← pos_iff_ne_zero, sphere] using hc

end WP.V5.MeasuredGeometry.RadialClass
