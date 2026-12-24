import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTriangular

/-! Rotation of an oriented orthonormal coframe and the spin term of its derivative. -/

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


def turn (t : ℝ) : Mat := !![Real.cos t,-Real.sin t; Real.sin t,Real.cos t]

def phase (t : ℝ) : ℂ := (Real.cos t - Complex.I * Real.sin t) ^ 2

theorem turn_cancel (t : ℝ) : turn t * turn (-t) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals nlinarith [Real.sin_sq_add_cos_sq t]

theorem turn_conjugate (t : ℝ) (a : ℂ) (b : ℝ) :
    turn (-t) * sl a b * turn t = sl (phase t * a) b := by
  have he : turn (-t) * sl a b * turn t =
      sl (phase t * a) ((Real.sin t ^ 2 + Real.cos t ^ 2) * b) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn,phase,sl,Matrix.mul_apply,Fin.sum_univ_two,sq,
        Complex.cos_ofReal_re,Complex.sin_ofReal_re]
    all_goals ring
  rwa [Real.sin_sq_add_cos_sq,one_mul] at he

theorem turn_product (t : ℝ) (a : ℂ) (b : ℝ) :
    sl a b * turn t = turn t * sl (phase t * a) b := by
  rw [← turn_conjugate,← mul_assoc,← mul_assoc,turn_cancel,one_mul]

theorem turn_derivative {θ : ℝ → ℝ} {v : ℝ} (h : HasDerivAt θ v 0) :
    HasDerivAt (fun s => turn (θ s)) (turn (θ 0) * sl 0 v) 0 := by
  have he : turn (θ 0) * sl 0 v =
      !![-Real.sin (θ 0) * v,-(Real.cos (θ 0) * v);
          Real.cos (θ 0) * v,-Real.sin (θ 0) * v] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turn,sl,Matrix.mul_apply,Fin.sum_univ_two]
  rw [he]
  exact entries_derivative h.cos h.sin.neg h.sin h.cos
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
