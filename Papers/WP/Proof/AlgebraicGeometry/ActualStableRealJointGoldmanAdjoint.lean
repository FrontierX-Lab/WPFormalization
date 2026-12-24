import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyComparison

/-! The adjoint action on two by two matrices and its normalized trace pairing. -/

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
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Goldman

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

theorem mul_inv (A : SL₂) : A.val * (A⁻¹).val = 1 := by
  change (A * A⁻¹).val = _
  rw [mul_inv_cancel]
  rfl

theorem inv_mul (A : SL₂) : (A⁻¹).val * A.val = 1 := by
  change (A⁻¹ * A).val = _
  rw [inv_mul_cancel]
  rfl

def conjugate (A : SL₂) : Mat →ₗ[ℝ] Mat where
  toFun X := A.val * X * (A⁻¹).val
  map_add' X Y := by simp only [mul_add,add_mul]
  map_smul' t X := by rw [mul_smul_comm,smul_mul_assoc]; rfl

def act (a : PSL2) := conjugate (QuotientGroup.mk_surjective a).choose

theorem act_proj (A : SL₂) (X : Mat) : act (proj A) X = A.val * X * (A⁻¹).val := by
  unfold act
  rcases sl_mk_eq_sign _ A (QuotientGroup.mk_surjective (proj A)).choose_spec with h|h
  · rw [h]; rfl
  rw [h]
  change (-A.val) * X * ((-A)⁻¹).val = _
  rw [inv_neg,Matrix.SpecialLinearGroup.coe_neg,neg_mul,neg_mul_neg]

theorem act_one (X : Mat) : act 1 X = X := by
  rw [← proj.map_one,act_proj]
  simp

theorem act_mul (a b : PSL2) (X : Mat) : act (a*b) X = act a (act b X) := by
  obtain ⟨A,ha⟩ := QuotientGroup.mk_surjective a
  obtain ⟨B,hb⟩ := QuotientGroup.mk_surjective b
  rw [← show proj A = a from ha,← show proj B = b from hb,← map_mul,act_proj,act_proj,
    act_proj,mul_inv_rev]
  simp only [Matrix.SpecialLinearGroup.coe_mul,mul_assoc]

theorem act_right (A : SL₂) (X : Mat) :
    act (proj A) X * A.val = A.val * X := by
  rw [act_proj,mul_assoc,inv_mul,mul_one]

def trace (X Y : Mat) : ℝ := 2 * Matrix.trace (X * Y)

theorem trace_add (X Y Z : Mat) : trace X (Y + Z) = trace X Y + trace X Z := by
  simp only [trace,mul_add,Matrix.trace_add]

theorem trace_sub (X Y Z : Mat) : trace X (Y - Z) = trace X Y - trace X Z := by
  simp only [trace,mul_sub,Matrix.trace_sub]

theorem trace_comm (X Y : Mat) : trace X Y = trace Y X := by
  rw [trace,trace,Matrix.trace_mul_comm]

theorem trace_smul (t : ℝ) (X Y : Mat) : trace X (t • Y) = t * trace X Y := by
  rw [trace,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,trace,mul_left_comm]

theorem trace_act (a : PSL2) (X Y : Mat) : trace (act a X) (act a Y) = trace X Y := by
  obtain ⟨A,ha⟩ := QuotientGroup.mk_surjective a
  rw [← show proj A = a from ha,trace,act_proj,act_proj]
  have he : A.val * X * (A⁻¹).val * (A.val * Y * (A⁻¹).val) =
      A.val * (X * Y * (A⁻¹).val) := by
    simp only [mul_assoc,← mul_assoc (A⁻¹).val A.val,inv_mul,one_mul]
  rw [he,Matrix.trace_mul_comm,mul_assoc,inv_mul,mul_one]
  rfl

end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
