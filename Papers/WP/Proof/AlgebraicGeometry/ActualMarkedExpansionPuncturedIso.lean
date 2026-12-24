import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedEtaleNodeExpansion
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionPuncturedIso

/-! The original marked chart expansion contracts isomorphically above the actual punctured node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

private theorem pullbackPuncturedIso {A E Z : Scheme} (f : E ⟶ A) (n : Z ⟶ A)
    (U : A.Opens) [IsIso (f ∣_ U)] :
    IsIso (pullback.snd f n ∣_ n ⁻¹ᵁ U) := by
  let h := (IsPullback.of_hasPullback f n).flip
  have hOpen : pullback.snd f n ⁻¹ᵁ (n ⁻¹ᵁ U) =
      pullback.snd f n ⁻¹ᵁ (n ⁻¹ᵁ U) ⊓ pullback.fst f n ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.w, inf_idem]
  have hSquare := Scheme.Hom.isPullback_resLE h (UT := f ⁻¹ᵁ U) (UX := n ⁻¹ᵁ U) le_rfl le_rfl hOpen
  simp only [Scheme.Hom.resLE_eq_morphismRestrict] at hSquare
  exact MorphismProperty.of_isPullback (P := .isomorphisms _) hSquare.flip (inferInstance : IsIso (f ∣_ U))

/-- The actual marked expansion on an étale chart contracts isomorphically over the inverse
image of the original complement of the closed node ideal. -/
theorem expandedEtaleChart_toOriginal_punctured_isIso {B : Type} [CommRing B] (u v : B)
    {Z : Scheme} (n : Z ⟶ Spec (CommRingCat.of (OriginalRing u v))) :
    IsIso (expandedEtaleChart_toOriginal u v n ∣_ n ⁻¹ᵁ originalNodePuncturedOpen u v) := by
  let : IsIso (contraction u v ∣_ originalNodePuncturedOpen u v) := contraction_onPuncturedOpen_isIso u v
  exact pullbackPuncturedIso (contraction u v) n (originalNodePuncturedOpen u v)

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
