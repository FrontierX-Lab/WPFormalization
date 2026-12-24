import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMarkedTwistDescent
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedTwistAdd

/-! The original physical one-parameter action needed in the actual
relative cuff chart, with the precise mixed-admissibility input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedSource

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (D : ReferencePants R P g) (i : Fin (pantsDimension g n))

/-- Geometry must retain the same original labelled mixed slice under
the literal raw dividing or HNN deformation. -/
def RetainsMixedSliceUnderPhysicalTwist : Prop :=
  ∀ (rho : BorderedWP.MarkedRepresentation P L) (sigma : Representation R) (t : ℝ),
    (∃ A : SL(2,ℝ),
      (SeparatingPresentation.{0} (D.sides i) ∧
        SeparatingTwistRelation (D.sides i) rho.val sigma A t) ∨
      ∃ S : NonseparatingSides (D.sides i), NonseparatingPresentation.{0} S ∧
        NonseparatingTwistRelation S rho.val sigma A t) →
    BorderedWP.MixedAdmissible P L sigma

/-- The original marked one-waist action has the exact additive real
parameter, including jointly continuous descent and its actual twisted
representative on every original marked point. -/
theorem original_bordered_joint_waist_action_of_retained_admissibility
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hKeep : RetainsMixedSliceUnderPhysicalTwist (L := L) D i) :
    ∃ f : BorderedWP.MarkedClass P L → ℝ → BorderedWP.MarkedClass P L,
      Continuous (fun z : BorderedWP.MarkedClass P L × ℝ => f z.1 z.2) ∧
      (∀ x, f x 0 = x) ∧ (∀ x s t, f (f x s) t = f x (s+t)) ∧
      (∀ (rho : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        ∃ tau : BorderedWP.MarkedRepresentation P L,
          BorderedWP.PhysicalTwistRelation D i rho tau t ∧
          f (BorderedWP.toMarkedClass rho) t = BorderedWP.toMarkedClass tau) ∧
      ∀ (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        BorderedWP.PhysicalTwistRelation D i rho tau t →
          f (BorderedWP.toMarkedClass rho) t = BorderedWP.toMarkedClass tau := by
  obtain ⟨F,hF,hRead⟩ := original_bordered_joint_waist_twist_of_retained_admissibility l D i hKeep
  let f (x : BorderedWP.MarkedClass P L) (t : ℝ) := F (x,t)
  have hExist (rho : BorderedWP.MarkedRepresentation P L) (t : ℝ) :
      ∃ tau : BorderedWP.MarkedRepresentation P L,
        BorderedWP.PhysicalTwistRelation D i rho tau t := by
    have hAx := marked_reference_axis_is_axial rho l (D.axis i)
    obtain ⟨s,_,hS⟩ := original_continuous_cuff_deformation (D.axis i) (D.sides i)
      (D.presentation i) (fun _ : Unit => rho.val) continuous_const (fun _ => hAx)
      (fun _ : Unit => t) continuous_const
    exact ⟨⟨s (),hKeep rho (s ()) t (hS ())⟩,hS ()⟩
  refine ⟨f,hF,?_,?_,?_,fun rho tau t h => hRead rho t tau h⟩
  · intro x
    obtain ⟨rho,rfl⟩ := Quot.exists_rep x
    exact hRead rho 0 rho (original_physicalTwistRelation_zero (D := D) i rho
      (marked_reference_axis_is_axial rho l (D.axis i)))
  · intro x s t
    obtain ⟨rho,rfl⟩ := Quot.exists_rep x
    obtain ⟨tau,hS⟩ := hExist rho s
    obtain ⟨eta,hT⟩ := hExist tau t
    have hs : f (BorderedWP.toMarkedClass rho) s = BorderedWP.toMarkedClass tau := hRead rho s tau hS
    have ht : f (BorderedWP.toMarkedClass tau) t = BorderedWP.toMarkedClass eta := hRead tau t eta hT
    change f (f (BorderedWP.toMarkedClass rho) s) t = f (BorderedWP.toMarkedClass rho) (s+t)
    rw [hs,ht]
    exact (hRead rho (s+t) eta (original_physicalTwistRelation_add i rho tau eta s t hS hT)).symm
  · intro rho t
    obtain ⟨tau,hτ⟩ := hExist rho t
    exact ⟨tau,hτ,hRead rho t tau hτ⟩

#print axioms original_bordered_joint_waist_action_of_retained_admissibility

end WP.V5.BoundaryRelabelProposal
