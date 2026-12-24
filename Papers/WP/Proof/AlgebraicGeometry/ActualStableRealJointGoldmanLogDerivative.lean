import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMoving

/-! The right logarithmic derivative of a smooth frame realizes its projective jet. -/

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


def adjLinear : Mat →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.adjugate
      map_add' := by
        intro X Y
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two,add_comm]
      map_smul' := by
        intro c X
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] }

theorem adj_inv (m : SL₂) : adjLinear m.val = (m⁻¹).val :=
  (Matrix.SpecialLinearGroup.coe_inv m).symm

def mat (A : ℝ × ℂ → SL₂) (p : ℝ × ℂ) : Mat := (A p).val

def generatorField (A : ℝ × ℂ → SL₂) (z : ℂ) :=
  slice (mat A) (1, 0) (0, z) * ((A (0, z))⁻¹).val

theorem generator_eq (A : ℝ × ℂ → SL₂) (z : ℂ) :
    slice (mat A) (1, 0) (0, z) = generatorField A z * mat A (0, z) := by
  rw [generatorField,mat,mul_assoc,inv_mul,mul_one]

variable {A : ℝ × ℂ → SL₂} {z : ℂ}

theorem generator_smooth (h : ContDiffAt ℝ ∞ (mat A) (0, z)) :
    ContDiffAt ℝ ∞ (generatorField A) z := by
  have hd : ContDiffAt ℝ ∞ (slice (mat A) (1, 0)) (0, z) :=
    (h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const
  have hi : ContDiffAt ℝ ∞ (fun p => ((A p)⁻¹).val) (0, z) := by
    simp_rw [← adj_inv]
    exact adjLinear.contDiff.contDiffAt.comp _ h
  have ht : ContDiffAt ℝ ∞ (fun y : ℂ => ((0 : ℝ), y)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ((matrixProduct.contDiff.contDiffAt.comp _ hd).clm_apply hi).comp z ht

theorem generator_jet (h : ContDiffAt ℝ ∞ (mat A) (0, z)) :
    Jet (fun t => proj (A (t, z))) (generatorField A z) := by
  refine ⟨fun t => A (t, z),Eventually.of_forall (fun _ => rfl),?_⟩
  intro i j
  let L : Mat →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  have hd := (h.differentiableAt (by simp)).hasFDerivAt.comp (0 : ℝ)
    ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (𝕜 := ℝ) z _))
  have hq := (L.hasFDerivAt.comp _ hd).hasDerivAt
  change HasDerivAt _ ((generatorField A z * mat A (0, z)) i j) 0
  rw [← generator_eq]
  exact hq
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
