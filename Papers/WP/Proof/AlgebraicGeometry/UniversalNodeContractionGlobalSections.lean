import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionCech
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpandedScheme
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionOverlapBaseChange
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! The actual contraction preserves regular functions on the expanded affine node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

private abbrev A := CommRingCat.of (OriginalRing u v)
private abbrev L := CommRingCat.of (LeftChart v)
private abbrev R := CommRingCat.of (RightChart u)
private abbrev O := CommRingCat.of (LaurentPolynomial B)

private abbrev leftChart : Spec (L v) ⟶ expandedCurve u v :=
  pushout.inl (overlapToNodalChart v false) (overlapToNodalChart u true)

private abbrev rightChart : Spec (R u) ⟶ expandedCurve u v :=
  pushout.inr (overlapToNodalChart v false) (overlapToNodalChart u true)

private abbrev leftRead : Γ(expandedCurve u v, ⊤) ⟶ L v :=
  (leftChart u v).appTop ≫ (Scheme.ΓSpecIso (L v)).hom

private abbrev rightRead : Γ(expandedCurve u v, ⊤) ⟶ R u :=
  (rightChart u v).appTop ≫ (Scheme.ΓSpecIso (R u)).hom

private theorem expansion_sections_isPullback :
    IsPullback (leftRead u v) (rightRead u v)
      (CommRingCat.ofHom (R := L v) (S := O (B := B)) (leftOverlap v).toRingHom)
      (CommRingCat.ofHom (R := R u) (S := O (B := B)) (rightOverlap u).toRingHom) := by
  let h := (IsPushout.of_hasPushout (overlapToNodalChart v false) (overlapToNodalChart u true)).op.flip.map Scheme.Γ
  change IsPullback (leftChart u v).appTop (rightChart u v).appTop
    (overlapToNodalChart v false).appTop (overlapToNodalChart u true).appTop at h
  refine h.of_iso (Iso.refl _) (Scheme.ΓSpecIso (L v)) (Scheme.ΓSpecIso (R u)) (Scheme.ΓSpecIso (O (B := B)))
    (by simp) (by simp) ?_ ?_
  · exact Scheme.ΓSpecIso_naturality _
  · exact Scheme.ΓSpecIso_naturality _

private abbrev regularFunctionsPullback : A u v ⟶ Γ(expandedCurve u v, ⊤) :=
  (Scheme.ΓSpecIso (A u v)).inv ≫ (contraction u v).appTop

private theorem contraction_sections_left :
    regularFunctionsPullback u v ≫ leftRead u v = CommRingCat.ofHom (contractLeft u v).toRingHom := by
  have h : leftChart u v ≫ contraction u v = Spec.map (CommRingCat.ofHom (contractLeft u v).toRingHom) :=
    pushout.inl_desc _ _ _
  rw [Category.assoc, ← Category.assoc (contraction u v).appTop, ← Scheme.Hom.comp_appTop, h,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

private theorem contraction_sections_right :
    regularFunctionsPullback u v ≫ rightRead u v = CommRingCat.ofHom (contractRight u v).toRingHom := by
  have h : rightChart u v ≫ contraction u v = Spec.map (CommRingCat.ofHom (contractRight u v).toRingHom) :=
    pushout.inr_desc _ _ _
  rw [Category.assoc, ← Category.assoc (contraction u v).appTop, ← Scheme.Hom.comp_appTop, h,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- Pulling back along the original contraction is an isomorphism on its genuine
ring of global regular functions over the original affine node. -/
theorem contraction_appTop_isIso : IsIso (contraction u v).appTop := by
  let h := (expansion_sections_isPullback u v).map (forget CommRingCat)
  let f := regularFunctionsPullback u v
  have hL (a : OriginalRing u v) : leftRead u v (f a) = contractLeft u v a :=
    ConcreteCategory.congr_hom (contraction_sections_left u v) a
  have hR (a : OriginalRing u v) : rightRead u v (f a) = contractRight u v a :=
    ConcreteCategory.congr_hom (contraction_sections_right u v) a
  have hb : Function.Bijective f := by
    constructor
    · intro a b hab
      have hl := (hL a).symm.trans ((congrArg (leftRead u v) hab).trans (hL b))
      have hr := (hR a).symm.trans ((congrArg (rightRead u v) hab).trans (hR b))
      have hc : leftOverlap v (contractLeft u v a) = rightOverlap u (contractRight u v a) :=
        AlgHom.congr_fun (contract_agrees_on_overlap u v) a
      obtain ⟨c, _, hunique⟩ := contraction_glue_regularFunctions u v _ _ hc
      exact (hunique a ⟨rfl, rfl⟩).trans (hunique b ⟨hl.symm, hr.symm⟩).symm
    · intro s
      have hs := ConcreteCategory.congr_hom (expansion_sections_isPullback u v).w s
      change leftOverlap v (leftRead u v s) = rightOverlap u (rightRead u v s) at hs
      obtain ⟨a, ha, _⟩ := contraction_glue_regularFunctions u v _ _ hs
      refine ⟨a, Types.ext_of_isPullback h ?_ ?_⟩
      · exact (hL a).trans ha.1
      · exact (hR a).trans ha.2
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr hb
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (A u v)).inv _

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
