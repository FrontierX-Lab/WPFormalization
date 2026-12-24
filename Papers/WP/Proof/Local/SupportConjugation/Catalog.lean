import Papers.WP.Proof.Local.SupportConjugation.Words

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.SupportConjugation
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.External.HyperbolicPacking
variable (S : QuotientSurface.{u}) (hc : S.domain=univ) (C : PrimitiveGeometry.{u,v} S)
  (h : DeckRegularity S) (g : Deck (sourceGroup S h)) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup S h) W)

lemma closedWordClass_conjugate (w : axialWords W) :
    closedWordClass S hc h C (conjugateWords (g : PSL2) W)
      (conjugateFamily (sourceGroup S h) g W D) (axialWordEquiv (sourceGroup S h) g W w)=
      closedWordClass S hc h C W D w := by
  unfold closedWordClass
  rw [conjugateFamily_root]
  exact source_class_conjugate_axis S hc C h g (D w).root

/-- The ACTUAL primitive CLOSED-geodesic catalogue is unchanged by a single
simultaneous deck conjugator. This is stronger than equal scalar lengths or
separate existence of conjugators for the individual tuple entries. -/
theorem closedWordCatalog_conjugate :
    closedWordCatalog S hc h C (conjugateWords (g : PSL2) W)
      (conjugateFamily (sourceGroup S h) g W D)=closedWordCatalog S hc h C W D := by
  ext gamma
  constructor
  · intro hgamma
    obtain ⟨w,_,he⟩ := Finset.mem_image.mp hgamma
    have hclass := closedWordClass_conjugate S hc C h g W D ((axialWordEquiv (sourceGroup S h) g W).symm w)
    rw [Equiv.apply_symm_apply] at hclass
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,hclass.symm.trans he⟩
  · intro hgamma
    obtain ⟨w,_,he⟩ := Finset.mem_image.mp hgamma
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,
      (closedWordClass_conjugate S hc C h g W D w).trans he⟩

end WP.V5.Local.SupportConjugation
