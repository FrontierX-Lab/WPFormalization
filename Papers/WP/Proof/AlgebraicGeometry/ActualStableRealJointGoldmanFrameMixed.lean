import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleRealized

/-! Mixed derivatives of a moving SL₂ frame in a local trivialization. -/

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



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def matrixProduct : Mat →L[ℝ] Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => LinearMap.toContinuousLinearMap (LinearMap.mul ℝ Mat X)
      map_add' := by
        intro X Y
        ext1 Z
        exact add_mul X Y Z
      map_smul' := by
        intro c X
        ext1 Z
        exact smul_mul_assoc c X Z }

theorem matrix_derivative {A B : E → Mat} {x : E} (h : DifferentiableAt ℝ A x)
    (k : DifferentiableAt ℝ B x) (v : E) :
    fderiv ℝ (fun y => A y * B y) x v =
      A x * fderiv ℝ B x v + fderiv ℝ A x v * B x := by
  have hd := (matrixProduct.hasFDerivAt.comp x h.hasFDerivAt).clm_apply k.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] Mat => L v) hd.fderiv

def slice (A : E → Mat) (v x : E) := fderiv ℝ A x v

theorem derivative_slice {A : E → Mat} {x : E} (h : ContDiffAt ℝ ∞ A x) (v : E) :
    HasFDerivAt (slice A v) ((fderiv ℝ (fderiv ℝ A) x).flip v) x := by
  have hf := (h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  exact (ContinuousLinearMap.apply ℝ Mat v).hasFDerivAt.comp x hf.hasFDerivAt

variable {A : ℝ × ℂ → Mat} {z : ℂ}

theorem mixed_frame (h : ContDiffAt ℝ ∞ A (0, z)) (w : ℂ) :
    fderiv ℝ (fun y => slice A (1, 0) (0, y)) z w =
      fderiv ℝ (fun t => slice A (0, w) (t, z)) 0 1 := by
  have ht := (derivative_slice h (1, 0)).comp z
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).prodMk (hasFDerivAt_id z))
  have hy := (derivative_slice h (0, w)).comp (0 : ℝ)
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (𝕜 := ℝ) z _))
  have h₁ := congrArg (fun L : ℂ →L[ℝ] Mat => L w) ht.fderiv
  have h₂ := congrArg (fun L : ℝ →L[ℝ] Mat => L 1) hy.fderiv
  exact h₁.trans (((h.isSymmSndFDerivAt (by simp)).eq (0, w) (1, 0)).trans h₂.symm)
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
