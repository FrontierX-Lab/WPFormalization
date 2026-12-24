import Papers.WP.Proof.Geometry.ActualSimpleCollarArea
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveClasses
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea
import Papers.WP.Proof.Local.ConformalWitness.Neighborhoods.NativeLift
import Mathlib.Analysis.SpecificLimits.Basic

/-! The actual root-fibre area bound in (X.1), at any finite radius around an
actual waist. Self-overlap of the projected tube is allowed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar PrimitiveAxisBridge
open WP.External.HyperbolicPacking

private theorem quotient_image_area_le (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (S : Set ℍ) (hS : MeasurableSet (OrbitSurface.projection Δ '' S)) :
    OrbitSurface.area Δ (OrbitSurface.projection Δ '' S)≤volume S := by
  rw [OrbitSurface.area_apply Δ hS,OrbitSurface.preimage_image_projection,Set.iUnion_inter]
  exact (measure_iUnion_le _).trans_eq ((OrbitSurface.isFundamentalDomain Δ).measure_eq_tsum S).symm

private theorem actual_primitive_tube_open_area_le (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (c : Classes.Primitive Δ) (R : ℝ) :
    OrbitSurface.area Δ {p | infDist p (Classes.trace Δ c)<R}≤
      ENNReal.ofReal (2*Classes.length Δ c*Real.sinh R) := by
  let u := Classes.representative Δ c
  let γ := (deckEquiv Δ).symm u.deck
  have hdeck : u.deck=deckEquiv Δ γ := ((deckEquiv Δ).apply_symm_apply u.deck).symm
  have hγ := representedAxis_hyperbolic Δ u γ hdeck
  have htrace := representedAxis_projected_trace_eq Δ u γ hγ hdeck
  change OrbitSurface.area Δ {p | infDist p (OrbitSurface.projection Δ '' range u.axis)<R}≤
    ENNReal.ofReal (2*u.period*Real.sinh R)
  rw [htrace,representedAxis_period_eq Δ u γ hdeck,←projection_image_axisPeriodStrip Δ γ hγ,
    ←volume_tubePeriodStrip γ hγ R]
  apply quotient_image_area_le Δ
  rw [projection_image_axisPeriodStrip Δ γ hγ]
  exact (isOpen_lt (continuous_infDist_pt _) continuous_const).measurableSet

/-- The genuine ambient, closed root fibre has area at most `2 L sinh R`,
without any collar-width, genus, or embedded-tube assumption. -/
theorem actual_primitive_root_fibre_area_le (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (c : Classes.Primitive Δ) (R : ℝ) :
    OrbitSurface.area Δ {p | infDist p (Classes.trace Δ c)≤R}≤
      ENNReal.ofReal (2*Classes.length Δ c*Real.sinh R) := by
  let r (k : ℕ) := R+1/((k:ℝ)+1)
  have hR : Tendsto r atTop (𝓝 R) := by
    simpa only [r,add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hL : Tendsto (fun k=>ENNReal.ofReal (2*Classes.length Δ c*Real.sinh (r k))) atTop
      (𝓝 (ENNReal.ofReal (2*Classes.length Δ c*Real.sinh R))) :=
    ENNReal.tendsto_ofReal (((Real.continuous_sinh.continuousAt.tendsto).comp hR).const_mul _)
  apply ge_of_tendsto hL
  apply Eventually.of_forall
  intro k
  apply (measure_mono ?_).trans (actual_primitive_tube_open_area_le Δ c (r k))
  intro p hp
  exact hp.trans_lt (lt_add_of_pos_right R (by positivity))

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.ConformalWitness.ShortNetwork
open WP.V5.Local.ConformalWitness.Neighborhoods WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint

/-- The area bound for the same inherited waist in the original PSL₂
rooted-surface model used by the local WP probability law. -/
theorem original_root_fibre_waist_area_le (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (c : Classes.Primitive l.group) (R : ℝ) :
    let := nativeMetric Γ
    WP.V5.Local.Representation.area Γ
      {p | infDist p (nativeLiftIsometry Γ l '' Classes.trace l.group c)≤R}≤
      ENNReal.ofReal (2*Classes.length l.group c*Real.sinh R) := by
  let := nativeMetric Γ
  let e := nativeLiftIsometry Γ l
  let U := {p | infDist p (e '' Classes.trace l.group c)≤R}
  have hU : MeasurableSet U := (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet
  have hEq : (liftForward Γ l) ⁻¹' U = {p | infDist p (Classes.trace l.group c)≤R} := by
    ext p
    change infDist (e p) (e '' Classes.trace l.group c)≤R ↔ _
    rw [Metric.infDist_image e.isometry]
    rfl
  change WP.V5.Local.Representation.area Γ U ≤ _
  rw [←(actual_lift_area_preserving Γ l).measure_preimage hU.nullMeasurableSet,hEq]
  exact actual_primitive_root_fibre_area_le l.group c R

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
