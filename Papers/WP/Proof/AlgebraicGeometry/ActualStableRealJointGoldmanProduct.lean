import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanJet

/-! Product rule for the right logarithmic differential of actual projective paths. -/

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



namespace Jet

variable {f g : ℝ → PSL2} {X Y : Mat}

theorem mul (h : Jet f X) (k : Jet g Y) :
    Jet (fun t => f t * g t) (X + act (f 0) Y) := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := k
  refine ⟨fun t => A t * B t,?_,fun i j => ?_⟩
  · filter_upwards [hA,hB] with t ha' hb'
    rw [map_mul,ha',hb']
  have hd : (X + act (f 0) Y) * (A 0 * B 0).val =
      X * (A 0).val * (B 0).val + (A 0).val * (Y * (B 0).val) := by
    rw [← hA.self_of_nhds,Matrix.SpecialLinearGroup.coe_mul,add_mul,
      ← mul_assoc,← mul_assoc (act _ _),act_right,mul_assoc (A 0).val]
  rw [hd]
  change HasDerivAt (fun t => ((A t).val * (B t).val) i j) _ 0
  have he (C D : Mat) : (C * D) i j = C i 0 * D 0 j + C i 1 * D 1 j := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
  rw [Matrix.add_apply,he _ (B 0).val,he (A 0).val]
  simp only [he (A _).val (B _).val]
  rw [add_add_add_comm]
  exact ((ha i 0).mul (hb 0 j)).add ((ha i 1).mul (hb 1 j))

theorem cancellation (h : Jet f X) (k : Jet (fun t => (f t)⁻¹) Y) :
    act (f 0) Y = -X := by
  have hm := (h.mul k).congr (g := fun _ => 1) (Eventually.of_forall fun _ => mul_inv_cancel _)
  exact eq_neg_of_add_eq_zero_right (hm.unique (const 1))

theorem conjugation {Z : Mat} (h : Jet f X) (k : Jet (fun t => (f t)⁻¹) Y)
    (l : Jet g Z) : Jet (fun t => f t * g t * (f t)⁻¹)
      (X + act (f 0) Z - act (f 0 * g 0 * (f 0)⁻¹) X) := by
  have he := h.cancellation k
  have hz : act (f 0 * g 0) Y = -act (f 0 * g 0 * (f 0)⁻¹) X := by
    rw [← map_neg,← he,← act_mul,inv_mul_cancel_right]
  rw [sub_eq_add_neg,← hz]
  exact (h.mul l).mul k

end Jet

def Direction (f : E → PSL2) (x v : E) (X : Mat) : Prop :=
  ∀ γ : ℝ → E, γ 0 = x → HasDerivAt γ v 0 → Jet (f ∘ γ) X

theorem direction {f : E → PSL2} {x : E} (h : Liftable f x) (v : E) :
    ∃ X, Direction f x v X := by
  obtain ⟨A,hA,ha⟩ := h
  let D : Mat := Matrix.of fun i j => fderiv ℝ (fun z => A z i j) x v
  refine ⟨D * ((A x)⁻¹).val,fun γ hγ hd => ⟨A ∘ γ,?_,fun i j => ?_⟩⟩
  · have ht := hd.continuousAt.tendsto
    rw [hγ] at ht
    exact ht.eventually ha
  have he : DifferentiableAt ℝ (fun z => A z i j) (γ 0) := by
    rw [hγ]
    exact (hA i j).differentiableAt one_ne_zero
  have hh := he.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  rw [hγ] at hh
  rw [Function.comp_apply,hγ,mul_assoc,inv_mul,mul_one]
  exact hh

end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
