import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesPeriodBeta
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueOverlap

/-! Angular derivative of a descended scalar with prescribed period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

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



variable {ρ : BorderedWP.MarkedRepresentation P L} {U W : Deck G.val → Mat}
    {a : Deck G.val} {X Y : Mat} {z : Deck G.val → ℝ}
open scoped Real
open Metric
open Drop.PuncturedStokes
open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
variable {R c : ℝ} {D d : ℂ → ℝ} {v : ℂ}

theorem near_half {v : ℂ} (hv : v.re < R) :
    ∀ᶠ y : ℂ in 𝓝 v, y.re < R :=
  Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hv)

theorem near_log (R : ℝ) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 ∧ (Complex.log w).re < R := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0 : ℂ) (Real.exp_pos R))] with w hn hw
  have h : w ≠ 0 := hn
  rw [mem_ball_zero_iff] at hw
  exact ⟨h, by rw [Complex.log_re]; exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h)).mpr hw⟩

theorem exp_angle (v : ℂ) :
    fderiv ℝ Complex.exp v Complex.I = Complex.I * Complex.exp v := by
  rw [((Complex.hasDerivAt_exp v).hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

theorem angle_scalar
    (he : ∀ w : ℂ, w.re < R → d (Complex.exp w) = D w - c / (2 * π) * w.im)
    (hd : ContDiffAt ℝ ∞ D v) (hs : ContDiffAt ℝ ∞ d (Complex.exp v)) (hv : v.re < R) :
    fderiv ℝ d (Complex.exp v) (Complex.I * Complex.exp v) =
      fderiv ℝ D v Complex.I - c / (2 * π) := by
  have h₁ := (hs.differentiableAt (by simp)).hasFDerivAt.comp v
    ((Complex.hasDerivAt_exp v).differentiableAt.restrictScalars ℝ).hasFDerivAt
  have h₂ := (hd.differentiableAt (by simp)).hasFDerivAt.sub
    (Complex.imCLM.hasFDerivAt.const_smul (c / (2 * π)))
  have h₃ : d ∘ Complex.exp =ᶠ[𝓝 v] fun w => D w - c / (2 * π) * w.im :=
    (near_half hv).mono fun w hw => he w hw
  have h₄ := congrArg (fun a : ℂ →L[ℝ] ℝ => a Complex.I)
    (h₁.unique (h₂.congr_of_eventuallyEq h₃))
  simpa only [ContinuousLinearMap.comp_apply,exp_angle,_root_.sub_apply,
    _root_.smul_apply,smul_eq_mul,Complex.imCLM_apply,Complex.I_im,mul_one] using h₄

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
