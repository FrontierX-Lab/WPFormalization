import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedCuffStableLetters
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickePSLInvariant

/-! The original cut determines a physical one-cuff twist uniquely.
An ambient representation can be reframed to the exact required
normalization within its same mixed slice and marked class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

/-- The genuine cuff presentations determine the raw physical twist of
an original representation before its admissibility is checked. -/
theorem original_bordered_raw_physical_twist_unique
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (i : Fin (pantsDimension g n))
    (rho tau eta : FN.Representation R) (t : ℝ)
    (hTau : ∃ A : SL(2, ℝ),
      (SeparatingPresentation.{0} (D.sides i) ∧
        SeparatingTwistRelation (D.sides i) rho tau A t) ∨
      ∃ S : NonseparatingSides (D.sides i), NonseparatingPresentation.{0} S ∧
        NonseparatingTwistRelation S rho tau A t)
    (hEta : ∃ A : SL(2, ℝ),
      (SeparatingPresentation.{0} (D.sides i) ∧
        SeparatingTwistRelation (D.sides i) rho eta A t) ∨
      ∃ S : NonseparatingSides (D.sides i), NonseparatingPresentation.{0} S ∧
        NonseparatingTwistRelation S rho eta A t) : tau = eta := by
  apply (show Injective (fun x : FN.Representation R => x.hom) from by
    rintro ⟨f⟩ ⟨g⟩ h
    exact congrArg FN.Representation.mk h)
  obtain ⟨A,hA | ⟨S,hS,hA⟩⟩ := hTau
  · obtain ⟨B,hB | ⟨T,_,_⟩⟩ := hEta
    · have hFrame : physicalAxisTranslation A t = physicalAxisTranslation B t :=
        actual_twist_translation_eq_of_normalizations A B _ hA.2.1.1
          (hA.2.1.2.symm.trans hB.2.1.2) t
      apply separating_hom_eq_of_same_side_values (D.sides i) hA.1
      · exact fun x => (hA.2.2.1 x).trans (hB.2.2.1 x).symm
      · intro x
        rw [hA.2.2.2 x,hB.2.2.2 x,hFrame]
    · exact (hA.1.1 T.stableLetter T.sideImage).elim
  · obtain ⟨B,hB | ⟨T,_,hB⟩⟩ := hEta
    · exact (hB.1.1 S.stableLetter S.sideImage).elim
    · have hB' := nonseparating_twist_change_stable_letter T S
        (physical_nonseparating_stable_letters_same_coset T S) rho eta B t hB
      have hFrame : physicalAxisTranslation A t = physicalAxisTranslation B t :=
        actual_twist_translation_eq_of_normalizations A B _ hA.1.1
          (hA.1.2.symm.trans hB'.1.2) t
      apply nonseparating_hom_eq_of_same_component_values S hS
      · rw [hA.2.2,hB'.2.2,hFrame]
      · exact fun x => (hA.2.1 x).trans (hB'.2.1 x).symm

/-- The actual physical deformation relation is single valued on a
literal mixed-end representation, with no coordinate chart premise. -/
theorem original_bordered_physical_twist_unique
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} {L : Fin n → ℝ}
    (i : Fin (pantsDimension g n))
    (rho tau eta : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (hTau : BorderedWP.PhysicalTwistRelation D i rho tau t)
    (hEta : BorderedWP.PhysicalTwistRelation D i rho eta t) : tau = eta := by
  exact Subtype.ext
    (original_bordered_raw_physical_twist_unique i rho.val tau.val eta.val t hTau hEta)

/-- The same mixed bordered holonomy can be postconjugated in the
original geometric slice, with the original marked point retained. -/
theorem original_bordered_postconjugated_representative
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (rho : BorderedWP.MarkedRepresentation P L) (c : PSL2) :
    ∃ eta : BorderedWP.MarkedRepresentation P L,
      BorderedWP.toMarkedClass eta = BorderedWP.toMarkedClass rho ∧
      ∀ b, eta.val.hom b = c*rho.val.hom b*c⁻¹ := by
  let Z : Set (Fin n) := {i | L i = 0}
  let x : LengthFace n Z := ⟨L,fun i => ⟨id,fun hi => by
    have hn : L i ≠ 0 := hi
    exact lt_of_le_of_ne (rho.property.nonnegative i) hn.symm⟩⟩
  let r : TotalRepresentation P Z := ⟨(x,rho.val),rho.property⟩
  obtain ⟨u,_,_,hL,hU⟩ := actual_fricke_postconjugates P Z r c
  let eta : BorderedWP.MarkedRepresentation P L := ⟨u.val.2,by
    have h : u.val.1.val = L := congrArg Subtype.val hL
    exact h ▸ u.property⟩
  refine ⟨eta,Quot.sound ⟨c,fun b => ?_⟩,hU⟩
  change rho.val.hom b = c⁻¹*u.val.2.hom b*c
  rw [hU]
  change rho.val.hom b = c⁻¹*(c*rho.val.hom b*c⁻¹)*c
  group

#print axioms original_bordered_physical_twist_unique
#print axioms original_bordered_postconjugated_representative

end WP.V5.BoundaryRelabelProposal
