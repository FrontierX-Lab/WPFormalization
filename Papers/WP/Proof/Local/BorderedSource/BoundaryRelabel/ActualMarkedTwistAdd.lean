import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistUniqueness
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousAxialPhysicalTranslation

/-! The literal original cut and stable-letter equations compose with
the addition of their physical real twist parameters. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_add)
open WP.V5.RootedHolonomy.PositiveFrame (project)

variable {R : CofiniteSurfaceGroup} {g n : ℕ}
  {P : PeripheralSystem R.val n} {L : Fin n → ℝ} {D : ReferencePants R P g}

private theorem physicalTranslation_add (A : SL(2,ℝ)) (s t : ℝ) :
    physicalAxisTranslation A (s+t) = physicalAxisTranslation A s * physicalAxisTranslation A t := by
  change project (A*diagonal (s+t)*A⁻¹) = project (A*diagonal s*A⁻¹)*project (A*diagonal t*A⁻¹)
  rw [diagonal_add,←map_mul]
  congr 1
  group

private theorem refAxis_deck_mem_left (a : PSLAxis R.val) (S : CutSides a) :
    a.deck ∈ componentStabilizer a S.left := by
  apply S.edgeLeft
  rw [S.edgeCyclic]
  exact Subgroup.mem_zpowers a.deck

private theorem samePhysicalTranslation_of_fixedDeck {a : PSLAxis R.val}
    {rho tau : Representation R} {A B : SL(2,ℝ)}
    (hEq : tau.hom a.deck = rho.hom a.deck)
    (hA : NormalizesImageAxis rho a.deck A) (hB : NormalizesImageAxis tau a.deck B) (t : ℝ) :
    physicalAxisTranslation A t = physicalAxisTranslation B t := by
  unfold NormalizesImageAxis at hB
  rw [hEq] at hB
  exact actual_twist_translation_eq_of_normalizations A B _ hA.1 (hA.2.symm.trans hB.2) t

/-- Zero real time fixes each actual original representative. -/
theorem original_physicalTwistRelation_zero
    (i : Fin (pantsDimension g n)) (rho : BorderedWP.MarkedRepresentation P L)
    (hAx : IsAxial (rho.val.hom (D.axis i).deck)) :
    BorderedWP.PhysicalTwistRelation D i rho rho 0 := by
  let b : AxialPSL := ⟨rho.val.hom (D.axis i).deck,hAx⟩
  obtain ⟨A,hL,hA,hT⟩ := exists_actualAxialPhysicalTranslation_frame b
  have h0 : physicalAxisTranslation A 0 = 1 :=
    (hT 0).symm.trans (actualAxialPhysicalTranslation_zero b)
  rcases D.presentation i with hSep | ⟨S,hS⟩
  · exact ⟨A,Or.inl ⟨hSep,⟨hL,hA⟩,fun _ => rfl,fun _ => by rw [h0,inv_one,one_mul,mul_one]⟩⟩
  · exact ⟨A,Or.inr ⟨S,hS,⟨hL,hA⟩,fun _ => rfl,by rw [h0,one_mul]⟩⟩

/-- Two deformations on the very same physical cuff compose by actual
addition, preserving the same original separating or HNN conventions. -/
theorem original_physicalTwistRelation_add
    (i : Fin (pantsDimension g n)) (rho tau eta : BorderedWP.MarkedRepresentation P L) (s t : ℝ)
    (hS : BorderedWP.PhysicalTwistRelation D i rho tau s)
    (hT : BorderedWP.PhysicalTwistRelation D i tau eta t) :
    BorderedWP.PhysicalTwistRelation D i rho eta (s+t) := by
  obtain ⟨A,hS | ⟨U,hU,hS⟩⟩ := hS
  · obtain ⟨B,hT | ⟨V,_,_⟩⟩ := hT
    · have hDeck := hS.2.2.1 ⟨(D.axis i).deck,refAxis_deck_mem_left (D.axis i) (D.sides i)⟩
      have hFrame := samePhysicalTranslation_of_fixedDeck hDeck hS.2.1 hT.2.1 t
      refine ⟨A,Or.inl ⟨hS.1,hS.2.1,fun v => (hT.2.2.1 v).trans (hS.2.2.1 v),fun v => ?_⟩⟩
      rw [hT.2.2.2 v,hS.2.2.2 v,←hFrame,add_comm s t,physicalTranslation_add]
      group
    · exact (hS.1.1 V.stableLetter V.sideImage).elim
  · obtain ⟨B,hT | ⟨V,_,hT⟩⟩ := hT
    · exact (hT.1.1 U.stableLetter U.sideImage).elim
    · have hT' := nonseparating_twist_change_stable_letter V U
        (physical_nonseparating_stable_letters_same_coset V U) tau.val eta.val B t hT
      have hDeck := hS.2.1 ⟨(D.axis i).deck,refAxis_deck_mem_left (D.axis i) (D.sides i)⟩
      have hFrame := samePhysicalTranslation_of_fixedDeck hDeck hS.1 hT'.1 t
      refine ⟨A,Or.inr ⟨U,hU,hS.1,fun v => (hT'.2.1 v).trans (hS.2.1 v),?_⟩⟩
      rw [hT'.2.2,hS.2.2,←hFrame,add_comm s t,physicalTranslation_add,mul_assoc]

#print axioms original_physicalTwistRelation_zero
#print axioms original_physicalTwistRelation_add

end WP.V5.BoundaryRelabelProposal
