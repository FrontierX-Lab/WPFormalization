import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExceptionalComplement
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeIncidenceProjContraction

/-! Scheme-theoretic rigidity over the original node contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable (K : Type) [Field K]

private theorem maps_equal_over_restrictIso {W X S : Scheme.{0}}
    (q : X ⟶ S) (U : S.Opens) [IsIso (q ∣_ U)]
    (a b : W ⟶ X) (h : a ≫ q = b ≫ q)
    (hU : ∀ w, q (a w) ∈ U) : a = b := by
  let V := q ⁻¹ᵁ U
  have ha : Set.range a ⊆ Set.range V.ι := by
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨a w, hU w⟩, rfl⟩
  have hb : Set.range b ⊆ Set.range V.ι := by
    rintro _ ⟨w, rfl⟩
    have hw : q (a w) = q (b w) := congrArg (fun f : W ⟶ S => f w) h
    refine ⟨⟨b w, ?_⟩, rfl⟩
    change q (b w) ∈ U
    rw [← hw]
    exact hU w
  let a' := IsOpenImmersion.lift V.ι a ha
  let b' := IsOpenImmersion.lift V.ι b hb
  have hₐ : a' ≫ V.ι = a := IsOpenImmersion.lift_fac _ _ _
  have hᵦ : b' ≫ V.ι = b := IsOpenImmersion.lift_fac _ _ _
  have he : (a' ≫ q ∣_ U) ≫ U.ι = (b' ≫ q ∣_ U) ≫ U.ι := by
    simp only [Category.assoc, morphismRestrict_ι]
    rw [← Category.assoc, ← Category.assoc b', hₐ, hᵦ, h]
  have h' : a' = b' := (cancel_mono (q ∣_ U)).mp ((cancel_mono U.ι).mp he)
  rw [← hₐ, ← hᵦ, h']

/-- An automorphism over the original contraction fixes its unchanged punctured scheme. -/
theorem expandedZero_punctured_fixed
    (e : expandedCurve (0 : K) 0 ≅ expandedCurve (0 : K) 0)
    (he : e.hom ≫ contraction (0 : K) 0 = contraction (0 : K) 0) :
    let U := contraction (0 : K) 0 ⁻¹ᵁ originalNodePuncturedOpen (0 : K) 0
    U.ι ≫ e.hom = U.ι := by
  let c := contraction (0 : K) 0
  let U := originalNodePuncturedOpen (0 : K) 0
  let i := (c ⁻¹ᵁ U).ι
  have : IsIso (c ∣_ U) := contraction_onPuncturedOpen_isIso (0 : K) 0
  change i ≫ e.hom = i
  symm
  apply maps_equal_over_restrictIso c U i (i ≫ e.hom)
  · rw [Category.assoc, he]
  · intro z
    exact z.property

private def restrictionIso
    (e : expandedCurve (0 : K) 0 ≅ expandedCurve (0 : K) 0)
    (he : e.hom ≫ contraction (0 : K) 0 = contraction (0 : K) 0) :
    projectiveLine K ≅ projectiveLine K := by
  let j := exceptionalInclusion K
  let p := NonzeroProjectiveLine.lineStructureMorphism K
  let c := contraction (0 : K) 0
  let H := exceptionalFibre_isPullback K
  have hei : e.inv ≫ c = c := by
    have h : e.hom ≫ c = c := he
    calc
      e.inv ≫ c = e.inv ≫ e.hom ≫ c := congrArg (e.inv ≫ ·) h.symm
      _ = c := by rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
  let f := H.lift (j ≫ e.hom) p (by rw [Category.assoc, he]; exact H.w)
  let g := H.lift (j ≫ e.inv) p (by
    change (j ≫ e.inv) ≫ c = _
    rw [Category.assoc, hei]
    exact H.w)
  have hf : f ≫ j = j ≫ e.hom := H.lift_fst _ _ _
  have hg : g ≫ j = j ≫ e.inv := H.lift_fst _ _ _
  have hfp : f ≫ p = p := H.lift_snd _ _ _
  have hgp : g ≫ p = p := H.lift_snd _ _ _
  exact {
    hom := f
    inv := g
    hom_inv_id := H.hom_ext
      (by rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
        e.hom_inv_id, Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, hgp, hfp, Category.id_comp])
    inv_hom_id := H.hom_ext
      (by rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc,
        e.inv_hom_id, Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, hfp, hgp, Category.id_comp]) }

private theorem restrictionIso_hom_inclusion
    (e : expandedCurve (0 : K) 0 ≅ expandedCurve (0 : K) 0)
    (he : e.hom ≫ contraction (0 : K) 0 = contraction (0 : K) 0) :
    (restrictionIso K e he).hom ≫ exceptionalInclusion K = exceptionalInclusion K ≫ e.hom :=
  (exceptionalFibre_isPullback K).lift_fst _ _ _

private theorem restrictionIso_hom_ground
    (e : expandedCurve (0 : K) 0 ≅ expandedCurve (0 : K) 0)
    (he : e.hom ≫ contraction (0 : K) 0 = contraction (0 : K) 0) :
    (restrictionIso K e he).hom ≫ NonzeroProjectiveLine.lineStructureMorphism K =
      NonzeroProjectiveLine.lineStructureMorphism K :=
  (exceptionalFibre_isPullback K).lift_snd _ _ _

/-- The actual marked expansion has no automorphism over the original contraction
once its two surviving branches are fixed. -/
theorem expandedZero_rigid_over_contraction_of_survivingBranches
    (e : expandedCurve (0 : K) 0 ≅ expandedCurve (0 : K) 0)
    (he : e.hom ≫ contraction (0 : K) 0 = contraction (0 : K) 0)
    (hm : expandedMark (0 : K) 0 ≫ e.hom = expandedMark (0 : K) 0)
    (hb : ∀ b, expandedZeroSurvivingBranch K b ≫ e.hom = expandedZeroSurvivingBranch K b) :
    e = Iso.refl _ := by
  let E := expandedCurve (0 : K) 0
  let J := exceptionalInclusion K
  let c := contraction (0 : K) 0
  let U := c ⁻¹ᵁ originalNodePuncturedOpen (0 : K) 0
  let i := coprod.desc U.ι J
  let e' := restrictionIso K e he
  have hE' : e' = Iso.refl _ := by
    apply exceptionalFibre_marked_rigid K e' (restrictionIso_hom_ground K e he)
    · rw [Category.assoc, restrictionIso_hom_inclusion, ← Category.assoc,
        exceptionalInclusion_zero_attachment, Category.assoc, hb]
    · rw [Category.assoc, restrictionIso_hom_inclusion, ← Category.assoc, exceptionalInclusion_one, hm]
    · rw [Category.assoc, restrictionIso_hom_inclusion, ← Category.assoc,
        exceptionalInclusion_infinity_attachment, Category.assoc, hb]
  have hfix : J ≫ e.hom = J := by
    have h := restrictionIso_hom_inclusion K e he
    change e'.hom ≫ J = J ≫ e.hom at h
    rw [hE', Iso.refl_hom, Category.id_comp] at h
    exact h.symm
  have : IsReduced E := expandedZero_reduced K
  have : IsProper c := contraction_isProper_of_incidenceProj (0 : K) 0
  have : Surjective i := expandedZero_exceptionalAndPunctured_surjective K
  apply Iso.ext
  apply ext_of_isDominant_of_isSeparated c (by rw [he, Iso.refl_hom, Category.id_comp]) i
  apply coprod.hom_ext
  · dsimp only [i]
    rw [← Category.assoc, ← Category.assoc, coprod.inl_desc,
      expandedZero_punctured_fixed K e he, Iso.refl_hom, Category.comp_id]
  · dsimp only [i]
    rw [← Category.assoc, ← Category.assoc, coprod.inr_desc,
      hfix, Iso.refl_hom, Category.comp_id]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
