import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOriginalMixedWaistTwists
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMarkedWaistAction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeSeparatingTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeNonseparatingTwist

/-! The exact original raw physical twist remains admissible on every
mixed slice and defines the original continuous additive waist action. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.ActualCutFibre WP.V5.Stage1.CoherentLift

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)
  {g n : ℕ} (st : Stable g n) {L : Fin n → ℝ}

local notation "S" => W₀.typeData g n st
local notation "P" => (S).referencePeripheral

variable (D : ReferencePants (W₀.typeData g n st).reference (W₀.typeData g n st).referencePeripheral g)
  (i : Fin (pantsDimension g n))

/-- Faithfulness, original marking, exact ends and actual convex core
all persist under the literal original raw physical twist. -/
theorem original_mixed_slice_retains_raw_physical_twist_native :
    RetainsMixedSliceUnderPhysicalTwist (L := L) D i := by
  intro rho sigma t h
  obtain ⟨Q,⟨hSep,hTw⟩ | ⟨S₁,hS₁,hTw⟩⟩ := h
  · obtain ⟨tau,hTau⟩ :=
      (actual_original_mixed_waist_has_exact_physical_twists_native W₀ st rho (D.axis i)
        (D.sides i) (D.simple i) Q hTw.1 t).1 hSep.1
    have hEq := separating_hom_eq_of_same_side_values (D.sides i) hSep sigma.hom tau.val.hom
      (fun v => (hTw.2.1 v).trans (hTau.2.1 v).symm)
      (fun v => (hTw.2.2 v).trans (hTau.2.2 v).symm)
    have he : sigma = tau.val := congrArg FN.Representation.mk hEq
    exact he.symm ▸ tau.property
  · obtain ⟨tau,hTau⟩ :=
      (actual_original_mixed_waist_has_exact_physical_twists_native W₀ st rho (D.axis i)
        (D.sides i) (D.simple i) Q hTw.1 t).2 S₁
    have hEq := nonseparating_hom_eq_of_same_component_values S₁ hS₁ sigma.hom tau.val.hom
      (hTw.2.2.trans hTau.2.2.symm)
      (fun v => (hTw.2.1 v).trans (hTau.2.1 v).symm)
    have he : sigma = tau.val := congrArg FN.Representation.mk hEq
    exact he.symm ▸ tau.property

include J in
/-- Faithfulness, original marking, exact ends and actual convex core
all persist under the literal original raw physical twist. -/
theorem original_mixed_slice_retains_raw_physical_twist :
    RetainsMixedSliceUnderPhysicalTwist (L := L) D i :=
  original_mixed_slice_retains_raw_physical_twist_native W₀ st D i

/-- The original marked one-waist action exists on every original
mixed length vector, with exact jointly continuous real time. -/
theorem original_bordered_joint_physical_waist_action_native
    (l : SL2Lift (Deck (W₀.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    ∃ f : BorderedWP.MarkedClass P L → ℝ → BorderedWP.MarkedClass P L,
      Continuous (fun z : BorderedWP.MarkedClass P L × ℝ => f z.1 z.2) ∧
      (∀ x, f x 0 = x) ∧ (∀ x s t, f (f x s) t = f x (s+t)) ∧
      (∀ (rho : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        ∃ tau : BorderedWP.MarkedRepresentation P L,
          BorderedWP.PhysicalTwistRelation D i rho tau t ∧
          f (BorderedWP.toMarkedClass rho) t = BorderedWP.toMarkedClass tau) ∧
      ∀ (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        BorderedWP.PhysicalTwistRelation D i rho tau t →
          f (BorderedWP.toMarkedClass rho) t = BorderedWP.toMarkedClass tau :=
  original_bordered_joint_waist_action_of_retained_admissibility D i l
    (original_mixed_slice_retains_raw_physical_twist_native W₀ st D i)

include J in
/-- The original marked one-waist action exists on every original
mixed length vector, with exact jointly continuous real time. -/
theorem original_bordered_joint_physical_waist_action
    (l : SL2Lift (Deck (W₀.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] :
    ∃ f : BorderedWP.MarkedClass P L → ℝ → BorderedWP.MarkedClass P L,
      Continuous (fun z : BorderedWP.MarkedClass P L × ℝ => f z.1 z.2) ∧
      (∀ x, f x 0 = x) ∧ (∀ x s t, f (f x s) t = f x (s+t)) ∧
      (∀ (rho : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        ∃ tau : BorderedWP.MarkedRepresentation P L,
          BorderedWP.PhysicalTwistRelation D i rho tau t ∧
          f (BorderedWP.toMarkedClass rho) t = BorderedWP.toMarkedClass tau) ∧
      ∀ (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        BorderedWP.PhysicalTwistRelation D i rho tau t →
          f (BorderedWP.toMarkedClass rho) t = BorderedWP.toMarkedClass tau :=
  original_bordered_joint_physical_waist_action_native W₀ st D i l

#print axioms original_mixed_slice_retains_raw_physical_twist
#print axioms original_bordered_joint_physical_waist_action

end WP.V5.BoundaryRelabelProposal
