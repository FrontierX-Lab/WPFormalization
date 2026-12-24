import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCommonMarkedFamily
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootCuspCount

/-! Exact area for the original finite strict quotient in the literal
labelled SL lift used by the marked Weil–Petersson chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.NativeQuotient
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead

/-- Every original finite realization's declared cusp lift has the
area of the actual developed surface. -/
theorem actual_finite_wp_labelled_lift_area (t : FiniteTree) (R : FiniteRealization t) :
    let _ := R.cusps.discrete
    let _ := R.cusps.free
    OrbitSurface.area R.cusps.lift.group univ =
      ENNReal.ofReal (2 * Real.pi * (t.1.numLeaves : ℝ)) := by
  let _ := R.cusps.discrete
  let _ := R.cusps.free
  have h := (liftForward_measurePreserving (openingOldReference R).val
    R.cusps.lift).measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  exact h.trans (actual_finite_developing_area R.geometry)

/-- The exact finite-area and genus-zero area identities of the original
lift are derived from the original finite code. -/
theorem actual_finite_wp_labelled_lift_cofinite (t : FiniteTree) (R : FiniteRealization t) :
    let _ := R.cusps.discrete
    let _ := R.cusps.free
    OrbitSurface.area R.cusps.lift.group univ ≠ ⊤ ∧
      (OrbitSurface.area R.cusps.lift.group univ).toReal =
        2 * Real.pi * (((t.1.numLeaves + 2 : ℕ) : ℝ) - 2) := by
  let _ := R.cusps.discrete
  let _ := R.cusps.free
  change OrbitSurface.area R.cusps.lift.group univ ≠ ⊤ ∧
      (OrbitSurface.area R.cusps.lift.group univ).toReal =
        2 * Real.pi * (((t.1.numLeaves + 2 : ℕ) : ℝ) - 2)
  rw [actual_finite_wp_labelled_lift_area t R]
  constructor
  · exact ENNReal.ofReal_ne_top
  · rw [ENNReal.toReal_ofReal (by positivity),Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right]

end WP.V5.Brownian.BC.FiniteForestGeometry
