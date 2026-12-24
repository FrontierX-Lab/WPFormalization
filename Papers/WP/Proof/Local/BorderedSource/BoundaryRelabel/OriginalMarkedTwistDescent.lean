import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalPhysicalTwistCoordinateAction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualContinuousCuffDeformation
import Papers.WP.Proof.Local.BorderedSource.MarkedReferenceStraightening

/-! The actual jointly continuous family on raw representations gives
a jointly continuous physical twist on the original marked quotient
as soon as those same deformed representations retain admissibility. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedSource

/-- The concrete admissibility statement is the remaining geometric
premise. Modding out by actual PSL conjugation introduces no extra
regularity hypothesis on the relative marked time coordinate. -/
theorem original_bordered_joint_waist_twist_of_retained_admissibility
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n))
    (hKeep : ∀ (rho : BorderedWP.MarkedRepresentation P L) (sigma : Representation R) (t : ℝ),
      (∃ A : SL(2,ℝ),
        (SeparatingPresentation.{0} (D.sides i) ∧
          SeparatingTwistRelation (D.sides i) rho.val sigma A t) ∨
        ∃ S : NonseparatingSides (D.sides i), NonseparatingPresentation.{0} S ∧
          NonseparatingTwistRelation S rho.val sigma A t) →
      BorderedWP.MixedAdmissible P L sigma) :
    ∃ f : BorderedWP.MarkedClass P L × ℝ → BorderedWP.MarkedClass P L,
      Continuous f ∧ ∀ (rho : BorderedWP.MarkedRepresentation P L) (t : ℝ)
          (sigma : BorderedWP.MarkedRepresentation P L),
        BorderedWP.PhysicalTwistRelation D i rho sigma t →
        f (BorderedWP.toMarkedClass rho,t) = BorderedWP.toMarkedClass sigma := by
  let X := BorderedWP.MarkedRepresentation P L × ℝ
  let x (u : X) := u.1.val
  have hx : Continuous x := continuous_subtype_val.comp continuous_fst
  have hAx (u : X) := marked_reference_axis_is_axial u.1 l (D.axis i)
  obtain ⟨raw,hRaw,hR⟩ := original_continuous_cuff_deformation (D.axis i) (D.sides i)
    (D.presentation i) x hx hAx (fun u : X => u.2) continuous_snd
  let move (u : X) : BorderedWP.MarkedRepresentation P L :=
    ⟨raw u,hKeep u.1 (raw u) u.2 (hR u)⟩
  have hMove : Continuous move := hRaw.subtype_mk _
  let q := BorderedWP.toMarkedClass (P := P) (L := L)
  let f (t : ℝ) : BorderedWP.MarkedClass P L → BorderedWP.MarkedClass P L :=
    Quot.lift (fun rho => q (move (rho,t))) (by
      intro rho sigma h
      exact original_physicalTwistRelation_conjugate_class D i rho (move (rho,t))
        sigma (move (sigma,t)) t (Quot.sound h) (hR (rho,t)) (hR (sigma,t)))
  let F (u : BorderedWP.MarkedClass P L × ℝ) := f u.2 u.1
  have hq : IsOpenQuotientMap q := original_mixed_marked_projection_isOpenQuotientMap
  have hc : Continuous F := by
    apply (hq.prodMap (IsOpenQuotientMap.id (X := ℝ))).continuous_comp_iff.mp
    exact continuous_quot_mk.comp hMove
  refine ⟨F,hc,fun rho t sigma h => ?_⟩
  have hs := original_bordered_physical_twist_unique i rho (move (rho,t)) sigma t (hR (rho,t)) h
  exact congrArg q hs

#print axioms original_bordered_joint_waist_twist_of_retained_admissibility

end WP.V5.BoundaryRelabelProposal
