import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneStokes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueJumpSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleTrace

/-! Differentiating the scalar-corrected trace gives the original area density. -/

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

open Pieces.Moving Pieces.Moving.FibreIntegral Physical.Liouville
variable {F H : ℂ → Mat} {p : ℂ} {f : ℂ → ℝ}

def traceForm (F H : ℂ → Mat) (f : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (dot (F z)).comp (fderiv ℝ H z) - fderiv ℝ f z

theorem traceForm_eval (F H : ℂ → Mat) (f : ℂ → ℝ) (w z : ℂ) :
    traceForm F H f z w = trace (F z) (fderiv ℝ H z w) - fderiv ℝ f z w := rfl

theorem traceForm_smooth (hF : ContDiffAt ℝ ∞ F p) (hH : ContDiffAt ℝ ∞ H p)
    (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (traceForm F H f) p :=
  ((dot.contDiff.contDiffAt.comp p hF).clm_comp (hH.fderiv_right (by simp))).sub
    (hf.fderiv_right (by simp))

theorem traceForm_deriv (hF : ContDiffAt ℝ ∞ F p) (hH : ContDiffAt ℝ ∞ H p)
    (hf : ContDiffAt ℝ ∞ f p) (v w : ℂ) :
    dir v (fun z => traceForm F H f z w) p =
      trace (F p) (fderiv ℝ (fderiv ℝ H) p v w) +
      trace (fderiv ℝ F p v) (fderiv ℝ H p w) - fderiv ℝ (fderiv ℝ f) p v w := by
  have ht := dot.hasFDerivAt.comp p (hF.differentiableAt (by simp)).hasFDerivAt
  have hh := (hH.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have h₁ := (ContinuousLinearMap.apply ℝ Mat w).hasFDerivAt.comp p hh.hasFDerivAt
  have ha := (hf.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have h₂ := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p ha.hasFDerivAt
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) ((ht.clm_apply h₁).sub h₂).fderiv

theorem traceForm_curl (hF : ContDiffAt ℝ ∞ F p) (hH : ContDiffAt ℝ ∞ H p)
    (hf : ContDiffAt ℝ ∞ f p) :
    Plane.curl (traceForm F H f) p = traceWedge (fderiv ℝ F p) (fderiv ℝ H p) := by
  rw [Plane.curl, traceForm_deriv hF hH hf, traceForm_deriv hF hH hf,
    (hH.isSymmSndFDerivAt (by simp)).eq 1 Complex.I,
    (hf.isSymmSndFDerivAt (by simp)).eq 1 Complex.I, traceWedge]
  ring

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
