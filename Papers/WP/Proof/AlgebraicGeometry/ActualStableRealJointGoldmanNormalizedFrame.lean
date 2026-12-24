import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFrameAngle

/-! The normalized matrix frame gives the metric coframe and its Levi-Civita spin. -/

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

def chartDensity (l : ℂ) (y : ℝ) := 2 * l.re - Real.log 2 - 2 * Real.log y

def chartSpin (l dl w : ℂ) (y : ℝ) :=
  -2 * dl.im - 2 * (Complex.exp l * w).re / y

theorem model_normalized (l dl w : ℂ) (θ κ : ℝ) {y : ℝ} (hy : 0 < y) :
    modelConnection (Real.sqrt y) (branchAngle l θ)
      (Complex.exp l * w).re ((Complex.exp l * w).im / (2 * Real.sqrt y))
      ((dl.im + κ) / 2) =
    sl (scale (chartDensity l y) * (Complex.exp (-Complex.I * θ) * w))
      ((-1 / 4) * chartSpin l dl w y + κ / 2) := by
  unfold modelConnection
  rw [triangular_complex _ _ (Real.sqrt_pos.mpr hy).ne',chartDensity,scale_log_frame _ hy]
  apply congrArg₂ sl
  · rw [← mul_assoc (-Complex.I),← mul_div_assoc,← mul_assoc,phase_scale]
    have hsq : (Real.sqrt y : ℂ) ^ 2 = (y : ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt hy.le]
    rw [hsq]
    push_cast
    ring
  rw [Real.sq_sqrt hy.le,chartSpin]
  ring

theorem density_derivative {a b : ℝ → ℂ} {l dl w : ℂ}
    (ha : HasDerivAt a (Complex.I * (Complex.exp l * w)) 0)
    (hb : HasDerivAt b (Complex.I * dl) 0) (hy : 0 < (a 0).im) :
    HasDerivAt (fun t => chartDensity (b t) (a t).im) (chartSpin l dl w (a 0).im) 0 := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hb
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ha
  have hg := (((hr.const_mul 2).sub_const (Real.log 2))).sub
    ((hi.log hy.ne').const_mul 2)
  convert hg using 1
  · rfl
  simp only [chartSpin,Complex.reCLM_apply,Complex.imCLM_apply,Complex.I_mul_re,
    Complex.I_mul_im,Function.comp_apply]
  ring
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
