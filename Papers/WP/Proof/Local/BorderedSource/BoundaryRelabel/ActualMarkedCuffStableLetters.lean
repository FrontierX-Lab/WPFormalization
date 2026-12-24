import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeReferenceCuffSides
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeNonseparatingTwist

/-! Based relative markings transport the words joining the
literal adjacent components of an original nonseparating cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

variable {Γ : SurfaceGroup}

private def deckImage (d : Deck Γ) (X : Set ℍ) : Set ℍ := (fun z : ℍ => (d : PSL2) • z) '' X

private theorem deckImage_mul (d e : Deck Γ) (X : Set ℍ) :
    deckImage (d*e) X = deckImage d (deckImage e X) := by
  rw [deckImage,deckImage,deckImage,image_image]
  apply image_congr
  intro z _
  exact mul_smul (d : PSL2) (e : PSL2) z

private theorem deckImage_inv (d : Deck Γ) (X : Set ℍ) :
    deckImage d⁻¹ (deckImage d X) = X := by
  rw [←deckImage_mul,inv_mul_cancel,deckImage]
  simp only [Subgroup.coe_one,one_smul,image_id']

private theorem deckImage_equivariant (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck Γ))
    (hEquiv : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (e g : PSL2) • F z)
    (d : Deck Γ) (X : Set ℍ) :
    F '' deckImage d X = deckImage (e d) (F '' X) := by
  rw [deckImage,deckImage,image_image,image_image]
  exact image_congr fun z _ => hEquiv d z

/-- The actual change between any two stable letters for the same
ordered pair lies in the original left component stabilizer. -/
theorem physical_nonseparating_stable_letters_same_coset
    {a : PSLAxis Γ} {U : CutSides a} (A B : NonseparatingSides U) :
    A.stableLetter⁻¹ * B.stableLetter ∈ componentStabilizer a U.left := by
  change deckImage (A.stableLetter⁻¹ * B.stableLetter)
    (componentRegion a U.left) = componentRegion a U.left
  have hB : deckImage B.stableLetter (componentRegion a U.left) =
      componentRegion a U.right := B.sideImage
  rw [deckImage_mul,hB,←A.sideImage]
  exact deckImage_inv A.stableLetter (componentRegion a U.left)

/-- The actual transported stable letter has its exact signed coset
in the relevant original component stabilizer. -/
theorem physical_nonseparating_stable_letter_marked_coset
    {a b : PSLAxis Γ} {U : CutSides a} {V : CutSides b}
    (A : NonseparatingSides U) (B : NonseparatingSides V)
    (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck Γ))
    (hEquiv : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (e g : PSL2) • F z)
    (flip : Bool)
    (hLeft : F '' componentRegion b V.left = componentRegion a
      (if flip then U.right else U.left))
    (hRight : F '' componentRegion b V.right = componentRegion a
      (if flip then U.left else U.right)) :
    (if flip then A.stableLetter else A.stableLetter⁻¹) * e B.stableLetter ∈
      componentStabilizer a (if flip then U.right else U.left) := by
  have hB : deckImage B.stableLetter (componentRegion b V.left) =
      componentRegion b V.right := B.sideImage
  have hA : deckImage A.stableLetter (componentRegion a U.left) =
      componentRegion a U.right := A.sideImage
  have h := congrArg (fun X : Set ℍ => F '' X) hB
  change F '' deckImage B.stableLetter (componentRegion b V.left) = _ at h
  rw [deckImage_equivariant F e hEquiv,hLeft,hRight] at h
  cases flip
  · change deckImage (A.stableLetter⁻¹ * e B.stableLetter)
      (componentRegion a U.left) = componentRegion a U.left
    change deckImage (e B.stableLetter) (componentRegion a U.left) = componentRegion a U.right at h
    rw [deckImage_mul,h,←hA]
    exact deckImage_inv _ _
  · change deckImage (A.stableLetter * e B.stableLetter)
      (componentRegion a U.right) = componentRegion a U.right
    change deckImage (e B.stableLetter) (componentRegion a U.right) = componentRegion a U.left at h
    rw [deckImage_mul,h,hA]

/-- The based geometric marking preserves whether the two original
regions belong to a single deck orbit. -/
theorem physical_cuff_marked_separating_iff
    {a b : PSLAxis Γ} (U : CutSides a) (V : CutSides b)
    (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck Γ))
    (hEquiv : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (e g : PSL2) • F z)
    (flip : Bool)
    (hLeft : F '' componentRegion b V.left = componentRegion a
      (if flip then U.right else U.left))
    (hRight : F '' componentRegion b V.right = componentRegion a
      (if flip then U.left else U.right)) :
    IsSeparatingCut U ↔ IsSeparatingCut V := by
  classical
  let A := componentRegion a (if flip then U.right else U.left)
  let B := componentRegion a (if flip then U.left else U.right)
  have hEquivalent :
      (∀ d : Deck Γ, deckImage d A ≠ B) ↔ IsSeparatingCut V := by
    constructor
    · intro h d hd
      have hI := congrArg (fun X : Set ℍ => F '' X)
        (show deckImage d (componentRegion b V.left) = componentRegion b V.right from hd)
      rw [deckImage_equivariant F e hEquiv,hLeft,hRight] at hI
      exact h (e d) hI
    · intro h d hd
      obtain ⟨d,rfl⟩ := e.surjective d
      apply h d
      change deckImage d (componentRegion b V.left) = componentRegion b V.right
      apply F.injective.image_injective
      rwa [deckImage_equivariant F e hEquiv,hLeft,hRight]
  refine Iff.trans ?_ hEquivalent
  cases flip
  · exact Iff.rfl
  · constructor
    · intro h d hd
      have hOpp := congrArg (deckImage d⁻¹) hd
      change deckImage d⁻¹ (deckImage d (componentRegion a U.right)) =
        deckImage d⁻¹ (componentRegion a U.left) at hOpp
      rw [deckImage_inv] at hOpp
      exact h d⁻¹ hOpp.symm
    · intro h d hd
      have hOpp := congrArg (deckImage d⁻¹)
        (show deckImage d (componentRegion a U.left) = componentRegion a U.right from hd)
      rw [deckImage_inv] at hOpp
      exact h d⁻¹ hOpp.symm

#print axioms physical_nonseparating_stable_letters_same_coset
#print axioms physical_nonseparating_stable_letter_marked_coset
#print axioms physical_cuff_marked_separating_iff

end WP.V5.BoundaryRelabelProposal
