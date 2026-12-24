import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanModel

/-! Angle and scale of the normalized rising frame in a holomorphic coordinate. -/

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

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP


open scoped Real

def branchAngle (l : ℂ) (θ : ℝ) := (l.im - π / 2 + θ) / 2

theorem phase_exp (θ : ℝ) : phase θ = Complex.exp (-(2 * θ : ℂ) * Complex.I) := by
  have h : (Real.cos θ : ℂ) - Complex.I * Real.sin θ =
      Complex.exp ((↑(-θ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re,Real.cos_neg]
      simp [Complex.cos_ofReal_re]
    rw [Complex.exp_ofReal_mul_I_im,Real.sin_neg]
    simp [Complex.sin_ofReal_re]
  rw [phase,h,sq,← Complex.exp_add,Complex.ofReal_neg]
  congr 1
  ring

theorem phase_scale (l : ℂ) (θ : ℝ) :
    phase (branchAngle l θ) * (-Complex.I * Complex.exp l) =
      (Real.exp l.re : ℂ) * Complex.exp (-Complex.I * θ) := by
  have he : -(2 * (branchAngle l θ : ℂ)) * Complex.I + l =
      ((π : ℂ) / 2 * Complex.I + (l.re : ℂ)) + -Complex.I * θ := by
    rw [branchAngle]
    push_cast
    have h : l = (l.re : ℂ) + l.im * Complex.I := by simp
    linear_combination h
  rw [phase_exp,← mul_assoc,mul_comm _ (-Complex.I),mul_assoc,← Complex.exp_add,he,
    Complex.exp_add,Complex.exp_add,Complex.exp_pi_div_two_mul_I,Complex.ofReal_exp,
    ← mul_assoc,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

theorem triangular_complex (s : ℝ) (u : ℂ) (hs : s ≠ 0) :
    ((↑(u.im / (2 * s)) : ℂ) / s - Complex.I * (u.re / (2 * s ^ 2) : ℝ)) =
      -Complex.I * u / (2 * (s : ℂ) ^ 2) := by
  have hi : (u.im : ℂ) - Complex.I * u.re = -Complex.I * u := by
    apply Complex.ext <;> simp
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs]
  linear_combination hi

theorem scale_log_frame (l : ℂ) {y : ℝ} (hy : 0 < y) :
    scale (2 * l.re - Real.log 2 - 2 * Real.log y) = Real.exp l.re / (2 * y) := by
  have he : 2 * l.re - Real.log 2 - 2 * Real.log y =
      (l.re + l.re) - Real.log 2 - (Real.log y + Real.log y) := by ring
  have hs := scale_sq (2 * l.re - Real.log 2 - 2 * Real.log y)
  rw [he,Real.exp_sub,Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log hy,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hs
  rw [he]
  refine (sq_eq_sq₀ (by unfold scale; positivity) (by positivity)).mp ?_
  rw [div_pow]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [hs]
  ring
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
