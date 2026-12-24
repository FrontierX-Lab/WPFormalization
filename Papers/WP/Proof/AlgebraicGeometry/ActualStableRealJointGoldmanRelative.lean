import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLoop

/-! Use parabolic cocycles to remove all dependence on boundary primitives. -/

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



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)


def EndCondition (ρ : Raw) (m : List Word) (U X : Co) :=
  ∀ b ∈ m, U b = cob ρ (X b) b

theorem primitive_independent (ρ : Raw) (U T : Co) (b : Word) (X Y Z : Mat)
    (hu : U b = cob ρ X b) (hy : T b = cob ρ Y b) (hz : T b = cob ρ Z b) :
    primitive ρ U Y b = primitive ρ U Z b := by
  let a := ρ.val.hom b
  have he : Y - act a Y = Z - act a Z := hy.symm.trans hz
  have hf : act a (Y - Z) = Y - Z := by
    rw [map_sub]
    rw [show act a Y = Y - (Y - act a Y) by abel,he]
    abel
  apply sub_eq_zero.mp
  unfold primitive
  rw [← trace_sub,← map_sub,hf,hu,cob,trace_comm,trace_sub]
  exact sub_eq_zero.mpr ((congrArg (fun W => trace W (act a X)) hf.symm).trans
    (trace_act _ _ _)).symm

def penalty (ρ : Raw) (m : List Word) (U X : Co) :=
  (m.map fun b => primitive ρ U (X b) b).sum

theorem penalty_value {ρ : Raw} {m : List Word} {U T X Y : Co} (hu : EndCondition ρ m U X)
    (ht : EndCondition ρ m T Y) (Z : Mat) (hz : ∀ b ∈ m, T b = cob ρ Z b) :
    penalty ρ m U Y = (m.map (primitive ρ U Z)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  exact primitive_independent ρ U T b _ _ _ (hu b hb) (ht b hb) (hz b hb)

abbrev Cut (D : ReferencePants G P g) (i : Fin d₀) := Separating D i ⊕ Loop D i

variable {i : Fin (WP.dimension g n)}

def ends : Cut D i → List Word
  | .inl R => R.left.ends ++ R.right.ends
  | .inr R => R.body.ends

def interior (ρ : Raw) (U T : Co) : Cut D i → ℝ
  | .inl R => evaluate R.left.chain (cup ρ U T) + evaluate R.right.chain (cup ρ U T)
  | .inr R => evaluate R.body.chain (cup ρ U T) +
      strip (cup ρ U T) (D.axis i).deck R.seam.stableLetter

def pairing (R : Cut D i) (ρ : Raw) (U T Y : Co) :=
  interior ρ U T R - penalty ρ (ends R) U Y

theorem contraction (R : Cut D i) {ρ : Raw} {U X Y : Co} (hu : Cocycle ρ U)
    (hx : EndCondition ρ (ends R) U X) (A : SL₂)
    (hA : NormalizesImageAxis ρ.val (D.axis i).deck A) (Z : Mat)
    (hy : EndCondition ρ (ends R) (tangent F ρ i + cob ρ Z) Y) :
    pairing R ρ U (tangent F ρ i + cob ρ Z) Y =
      trace (U (D.axis i).deck) (generator A) := by
  rcases R with R|R
  · have he (T Y : Co) (h : EndCondition ρ (ends (D := D) (i := i) (.inl R)) T Y) :
        EndCondition ρ R.left.ends T Y ∧ EndCondition ρ R.right.ends T Y :=
      ⟨fun _ hb => h _ (List.mem_append_left _ hb),fun _ hb => h _ (List.mem_append_right _ hb)⟩
    obtain ⟨hl,hr⟩ := he _ _ hx
    obtain ⟨hl',hr'⟩ := he _ _ hy
    have hp : penalty ρ (R.left.ends ++ R.right.ends) U Y =
        penalty ρ R.left.ends U Y + penalty ρ R.right.ends U Y := by
      simp only [penalty,List.map_append,List.sum_append]
    rw [pairing,ends,interior,hp,penalty_value hl hl' Z
      (fun b hb => tangent_left_add F _ _ hA _ _ (R.left.ends_inside b hb)),
      penalty_value hr hr' (generator A + Z)
        (fun b hb => tangent_right_add F _ _ hA _ _ (R.right.ends_inside b hb)),
      ← R.contraction F hu A hA Z,Separating.form,relative,relative]
    ring
  have hp := penalty_value (m := R.body.ends) hx hy Z
    (fun b hb => tangent_left_add F _ _ hA _ _ (R.body.ends_inside b hb))
  rw [pairing,ends,interior,hp,← R.contraction F hu A hA Z,Loop.form,relative]
  ring


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
