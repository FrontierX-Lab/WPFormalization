import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPositiveJacobian
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspQParam
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanJacobian

/-! Positive peripheral motion in the ordered height and circle variables of a cap. -/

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

def capStrip : ℂ →L[ℝ] ℂ :=
  I₀ • Complex.conjCLE.toContinuousLinearMap

theorem cap_coordinates (z : ℂ) : (capStrip z).re = z.im ∧ (capStrip z).im = z.re := by
  simp [capStrip]

theorem cap_period (z : ℂ) : capStrip (z + I₀) = capStrip z + 1 := by
  rw [map_add]
  simp [capStrip]

theorem positive_strip {a : PSL2} (ha : PositiveParabolicPSL a) :
    ∃ P : PSL2, P * proj (unipotent 1) * P⁻¹ = a ∧
      ∀ z : ℂ, 0 < z.re →
        mobius P (capStrip (z + I₀)) = mobius a (mobius P (capStrip z)) := by
  obtain ⟨P, hP⟩ := isConj_iff.mp ha
  change P * proj (unipotent 1) * P⁻¹ = a at hP
  refine ⟨P, hP, ?_⟩
  intro z hz
  let w : ℍ := ⟨capStrip z, (cap_coordinates z).2.symm ▸ hz⟩
  have hw : capStrip (z + I₀) = ↑(proj (unipotent 1) • w) := by
    rw [cap_period]
    change capStrip z + 1 = ↑(unipotent 1 • w)
    rw [unipotent_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one]
    exact add_comm _ _
  rw [hw, mobius_apply]
  change _ = mobius a (mobius P w)
  rw [mobius_apply, mobius_apply, ← mul_smul, ← mul_smul, ← hP]
  simp [mul_assoc]

def capParameter : ℂ → ℂ := qParam 1 ∘ capStrip

theorem cap_radius (z : ℂ) : ‖capParameter z‖ = Real.exp (-2 * π * z.re) := by
  rw [capParameter, Function.comp_apply, norm_qParam, (cap_coordinates z).2]
  congr 1
  ring

theorem cap_periodic (z : ℂ) : capParameter (z + I₀) = capParameter z := by
  rw [capParameter, Function.comp_apply, cap_period]
  simp only [Function.comp_apply, qParam, Complex.ofReal_one, div_one, mul_add,
    mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I]

theorem cap_jacobian (z : ℂ) :
    (fderiv ℝ capParameter z).det = -(‖capParameter z‖ * (2 * π)) ^ 2 := by
  let a : ℂ := capParameter z * (2 * π * I₀)
  let M := fderiv ℝ capParameter z
  have he (v : ℂ) : M v = capStrip v * a := by
    have hd := ((q_derivative 1 (capStrip z)).hasFDerivAt.restrictScalars ℝ).comp z
      capStrip.hasFDerivAt
    change fderiv ℝ (qParam 1 ∘ capStrip) z v = _
    rw [hd.fderiv]
    simp only [Complex.ofReal_one, div_one]
    rfl
  have h : M.det = (M 1).re * (M I₀).im - (M 1).im * (M I₀).re := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, mul_comm]
  have hn : ‖a‖ = ‖capParameter z‖ * (2 * π) := by
    simp [a, Real.norm_of_nonneg Real.pi_pos.le]
  change M.det = _
  rw [h, he, he, ← hn, Complex.sq_norm, Complex.normSq_apply]
  simp [capStrip]
  ring

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
