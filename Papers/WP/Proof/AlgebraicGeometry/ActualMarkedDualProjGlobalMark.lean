import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedDualProjGlobalChange

/-! The global Cartesian comparison sends the quotient mark to the
original quotient mark, for every choice of covers of the two sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {σ : S ⟶ X} [IsClosedImmersion σ] {t : T ⟶ Y} [IsClosedImmersion t]
    {g : Y ⟶ X} {k : T ⟶ S} (H : IsPullback t k g σ)
    (B : X.affineOpens) (hB : σ ⁻¹ᵁ B.val = ⊤) (hC : IsAffineOpen (g ⁻¹ᵁ B.val))

private abbrev C : Y.affineOpens := ⟨g ⁻¹ᵁ B.val,hC⟩
private abbrev p := actualIdealDualRelativeProj_toBase σ.ker
private abbrev q := actualIdealDualRelativeProj_toBase t.ker
private abbrev i := colimit.ι (actualAffineIdealDualProjDiagram t.ker) (C B hC)
private abbrev j := colimit.ι (actualAffineIdealDualProjDiagram σ.ker) B
private abbrev v := actualAffineIdealDualProj_toBase t.ker (C B hC)

variable (P : ActualMarkedDualProjChange (σ.ker.ideal B) (t.ker.ideal (C B hC)) (g.app B.val).hom)

private abbrev I := σ.ker.ideal B
private abbrev J := t.ker.ideal (C B hC)
private abbrev mk {A : Type} [CommRing A] (L : Ideal A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L))
private abbrev n := Spec.map (CommRingCat.ofHom
  (Ideal.quotientMap (J (t := t) B hC) (g.app B.val).hom P.ideal))
private abbrev Line {D : Scheme.{0}} {E : Scheme.{0}} (a : D ⟶ E) (U : E.affineOpens) :=
  IdealDualCoefficientCokernel (a.ker.ideal U) ≃ₗ[Γ(E, U.val) ⧸ a.ker.ideal U]
    Γ(E, U.val) ⧸ a.ker.ideal U

include H

omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from Y))] in
private theorem mark_square
    (l : (t ⁻¹ᵁ (C B hC).val).toScheme ⟶ (σ ⁻¹ᵁ B.val).toScheme)
    (hl : l ≫ (σ ⁻¹ᵁ B.val).ι = (t ⁻¹ᵁ (C B hC).val).ι ≫ k) :
    (actualClosedMarkAffineQuotientIso t (C B hC)).hom ≫ n B hC P =
      l ≫ (actualClosedMarkAffineQuotientIso σ B).hom := by
  let m := mk (I (σ := σ) B) ≫ B.property.fromSpec
  let E := actualClosedMarkAffineQuotientIso σ B
  have hm : E.hom ≫ m = (σ ⁻¹ᵁ B.val).ι ≫ σ :=
    actualClosedMarkAffineQuotientIso_original σ B
  let _ : Mono m := by
    have h : m = E.inv ≫ (σ ⁻¹ᵁ B.val).ι ≫ σ := by rw [← hm, Iso.inv_hom_id_assoc]
    rw [h]
    infer_instance
  have h₁ : n B hC P ≫ mk (I (σ := σ) B) =
      mk (J (t := t) B hC) ≫ Spec.map (g.app B.val) := by
    unfold n mk
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun _ => rfl
  have h₂ : Spec.map (g.app B.val) ≫ B.property.fromSpec = (C B hC).property.fromSpec ≫ g := by
    rw [g.app_eq_appLE]
    exact IsAffineOpen.SpecMap_appLE_fromSpec g B.property hC le_rfl
  have h₃ : n B hC P ≫ m = (mk (J (t := t) B hC) ≫ (C B hC).property.fromSpec) ≫ g := by
    rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]
  apply (cancel_mono m).mp
  rw [Category.assoc, Category.assoc l, hm, h₃, ← Category.assoc,
    actualClosedMarkAffineQuotientIso_original, ← Category.assoc l, hl,
    Category.assoc, Category.assoc, H.w]

include hB

set_option maxHeartbeats 2900000 in
-- Cancel the genuine full preimage of the mark before changing affine quotient coordinates.
/-- The prescribed comparison on a single chart determines the full marking. -/
theorem actualMarkedDualProj_globalChange_mark
    (f : actualIdealDualRelativeProj t.ker ⟶ actualIdealDualRelativeProj σ.ker)
    (hf : i (t := t) B hC ≫ f = P.hom ≫ j (σ := σ) B)
    (e : Line σ B) (e' : Line t (C B hC))
    {M N : Type} (U : M → X.affineOpens) (hU : ∀ x : S, ∃ i, σ x ∈ (U i).val)
    (E : ∀ i, Line σ (U i)) (V : N → Y.affineOpens) (hV : ∀ y : T, ∃ i, t y ∈ (V i).val)
    (F : ∀ i, Line t (V i)) :
    actualClosedMarkGlobalLift t V hV F ≫ f = k ≫ actualClosedMarkGlobalLift σ U hU E := by
  let D := t ⁻¹ᵁ (C B hC).val
  have hD : D = ⊤ := by
    change t ⁻¹ᵁ g ⁻¹ᵁ B.val = ⊤
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage, hB,
      Scheme.Hom.preimage_top]
  let _ : IsIso D.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top D.ι (by rw [hD]; simp)
  let l := k.resLE (σ ⁻¹ᵁ B.val) D (by rw [hB, Scheme.Hom.preimage_top]; exact le_top)
  have hl : l ≫ (σ ⁻¹ᵁ B.val).ι = D.ι ≫ k := Scheme.Hom.resLE_comp_ι _ _
  have he := mark_square H B hC P l hl
  apply (cancel_epi D.ι).mp
  rw [← Category.assoc, actualClosedMarkGlobalLift_restrict t V hV F (C B hC) e',
    Category.assoc, hf, ← Category.assoc D.ι, ← hl, Category.assoc,
    actualClosedMarkGlobalLift_restrict σ U hU E B e]
  unfold actualClosedMarkToAffineProj
  rw [Category.assoc, ← Category.assoc (idealDualCanonicalMark _ _), P.marked e e',
    Category.assoc, ← Category.assoc (actualClosedMarkAffineQuotientIso _ _).hom, he,
    Category.assoc, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
