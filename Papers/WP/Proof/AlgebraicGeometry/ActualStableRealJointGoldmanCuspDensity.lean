import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCuspStrip

/-! Signed hyperbolic density of the peripheral strip in exponential cusp coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open scoped MatrixGroups UpperHalfPlane ComplexConjugate Real
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open Function.Periodic
local notation "I₀" => Complex.I
local notation "SL₂" => SL(2, ℝ)

local notation "β₀" => Physical.Liouville.beta

theorem cap_density {z : ℂ} (hz : 0 < z.re) :
    (fderiv ℝ capParameter z).det * Real.exp (cuspModel 0 (capParameter z)) =
      -(2 * z.re ^ 2)⁻¹ := by
  have hn : 0 < ‖capParameter z‖ := by rw [cap_radius]; positivity
  have hl : Real.log ‖capParameter z‖ = -(2 * π * z.re) := by
    rw [cap_radius, Real.log_exp]
    ring
  have hp : 0 < 2 * π * z.re := by positivity
  have hs (r : ℝ) (hr : 0 < r) : Real.exp (2 * Real.log r) = r ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hr, sq]
  rw [cap_jacobian, cuspModel, sub_zero, Real.exp_sub, Real.exp_sub, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), hs _ hn, hl, Real.log_neg_eq_log, hs _ hp]
  field_simp

def stripTrace (z a : ℂ) (p : PSL2) : ℝ :=
  let L := fderiv ℝ capParameter z
  let t := cuspModel 0 (capParameter z)
  trace (act p (β₀ t a (L 1))) (act p (β₀ t (I₀ * a) (L I₀))) -
    trace (act p (β₀ t a (L I₀))) (act p (β₀ t (I₀ * a) (L 1)))

theorem strip_trace {z : ℂ} (hz : 0 < z.re) (a : ℂ) (p : PSL2) :
    stripTrace z a p = -(2 * ‖a‖ ^ 2) / z.re ^ 2 := by
  have hm : (a * conj (I₀ * a)).im = -‖a‖ ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
  rw [stripTrace, trace_jacobian, trace_beta, hm]
  calc
    _ = 4 * ((fderiv ℝ capParameter z).det *
        Real.exp (cuspModel 0 (capParameter z))) * ‖a‖ ^ 2 := by ring
    _ = _ := by rw [cap_density hz]; field_simp; ring

theorem strip_negative {z a : ℂ} (hz : 0 < z.re) (ha : a ≠ 0) (p : PSL2) :
    stripTrace z a p < 0 := by
  rw [strip_trace hz]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
