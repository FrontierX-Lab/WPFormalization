import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreRestrictIso

/-! Actual comparison isomorphisms on target opens survive all affine or nonaffine base changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- An isomorphism on the original target open remains an isomorphism on that open
after any actual Cartesian square. -/
theorem actualMorphismRestrict_isIso_of_isPullback
    {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'} {a : X' ⟶ X} {b : Y' ⟶ Y}
    (H : IsPullback g a b f) (U : Y.Opens) (hIso : IsIso (f ∣_ U)) :
    IsIso (g ∣_ b ⁻¹ᵁ U) := by
  let V := b ⁻¹ᵁ U
  let W := g ⁻¹ᵁ V
  let P := f ⁻¹ᵁ U
  let e := g ∣_ V
  have hPreimage : W = a ⁻¹ᵁ P := by
    change g ⁻¹ᵁ (b ⁻¹ᵁ U) = a ⁻¹ᵁ (f ⁻¹ᵁ U)
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, H.w]
  let k := (X'.isoOfEq hPreimage).hom ≫ (a ∣_ P)
  let l := b ∣_ U
  have hk : k ≫ P.ι = W.ι ≫ a := by
    change ((X'.isoOfEq hPreimage).hom ≫ (a ∣_ P)) ≫ P.ι = W.ι ≫ a
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.isoOfEq_hom_ι]
  have hl : l ≫ U.ι = V.ι ≫ b := morphismRestrict_ι _ _
  have hSquare : e ≫ l = k ≫ (f ∣_ U) := by
    apply (cancel_mono U.ι).mp
    calc
      _ = W.ι ≫ g ≫ b := by
        rw [Category.assoc, hl, ← Category.assoc,
          show e ≫ V.ι = W.ι ≫ g from morphismRestrict_ι _ _, Category.assoc]
      _ = W.ι ≫ a ≫ f := congrArg (W.ι ≫ ·) H.w
      _ = (k ≫ P.ι) ≫ f := congrArg (fun m : W.toScheme ⟶ X => m ≫ f) hk.symm
      _ = k ≫ P.ι ≫ f := Category.assoc k P.ι f
      _ = k ≫ (f ∣_ U) ≫ U.ι :=
        congrArg (fun h : P.toScheme ⟶ Y => k ≫ h) (morphismRestrict_ι f U).symm
      _ = _ := (Category.assoc k (f ∣_ U) U.ι).symm
  have hOuter : IsPullback e (k ≫ P.ι) (l ≫ U.ι) f := by
    simpa only [hk, hl] using (isPullback_morphismRestrict g V).paste_vert H
  exact (hOuter.of_bot hSquare (isPullback_morphismRestrict f U)).isIso_fst_of_isIso hIso

/-- The restriction of the actual relative comparison to the pulled-back target open
is an isomorphism whenever the original restriction is. -/
theorem actualBaseChangedRelativeMap_restrict_isIso_of_original_restrict
    {X Y S T : Scheme.{0}} (f : X ⟶ Y) (q : Y ⟶ S) (u : T ⟶ S)
    (U : Y.Opens) (hIso : IsIso (f ∣_ U)) :
    IsIso (actualBaseChangedRelativeMap f q u ∣_ pullback.fst q u ⁻¹ᵁ U) :=
  actualMorphismRestrict_isIso_of_isPullback (isPullback_actualBaseChangedRelativeMap f q u) U hIso

end WP.AlgebraicGeometry
