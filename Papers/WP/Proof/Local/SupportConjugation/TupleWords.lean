import Papers.WP.Proof.Local.SupportConjugation.Catalog
import Papers.WP.Proof.Local.TupleAnnular.ShortWordBounds

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.TupleAnnular

lemma conjugate_basedLetters {j : ℕ} (g : PSL2) (a : Fin j → PSL2) :
    conjugateWords g (basedLetters a)=basedLetters (fun i => g*a i*g⁻¹) := by
  unfold conjugateWords basedLetters
  rw [Finset.image_union,Finset.image_image,Finset.image_image]
  change Finset.univ.image (fun i => (MulAut.conj g) (a i)) ∪
    Finset.univ.image (fun i => (MulAut.conj g) ((a i)⁻¹)) =
      Finset.univ.image (fun i => (MulAut.conj g) (a i)) ∪
        Finset.univ.image (fun i => ((MulAut.conj g) (a i))⁻¹)
  simp only [map_inv]


/-- ONE simultaneous conjugator transforms the WHOLE original B union B²,
including inverse letters and both orders of every pair product. -/
theorem conjugate_shortBasedWords {j : ℕ} (g : PSL2) (a : Fin j → PSL2) :
    conjugateWords g (shortBasedWords a)=shortBasedWords (fun i => g*a i*g⁻¹) := by
  change (basedLetters a ∪ basedLetters a*basedLetters a).image (MulAut.conj g)=_
  rw [Finset.image_union,Finset.image_mul (MulAut.conj g)]
  change conjugateWords g (basedLetters a) ∪
    conjugateWords g (basedLetters a)*conjugateWords g (basedLetters a)=_
  rw [conjugate_basedLetters]
  rfl

end WP.V5.Local.SupportConjugation
