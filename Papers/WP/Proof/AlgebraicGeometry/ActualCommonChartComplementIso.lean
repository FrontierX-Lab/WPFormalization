import Papers.WP.Proof.AlgebraicGeometry.ActualLiftOverComplementIso

/-! A common Cartesian chart extends to an isomorphism when both
projections are unchanged on the complementary open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y S U : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S}
    {C : S.affineOpens} {i : U ⟶ X} {j : U ⟶ Y} {u : U ⟶ Spec Γ(S, C.val)}
    (H : IsPullback i u p C.property.fromSpec)
    (K : IsPullback j u q C.property.fromSpec)
    (V : S.Opens) (h : ⊤ ≤ C.val ⊔ V)

include H in
private theorem chart_iso :
    ∃ e : (p ⁻¹ᵁ C.val).toScheme ≅ U, e.hom ≫ i = (p ⁻¹ᵁ C.val).ι := by
  let W := p ⁻¹ᵁ C.val
  let _ : IsOpenImmersion i :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) H.flip inferInstance
  let t := p.resLE C.val W le_rfl ≫ C.val.toSpecΓ
  have ht : W.ι ≫ p = t ≫ C.property.fromSpec := by
    rw [Category.assoc, IsAffineOpen.toSpecΓ_fromSpec, Scheme.Hom.resLE_comp_ι]
  let a := H.lift W.ι t ht
  have ha : a ≫ i = W.ι := H.lift_fst _ _ _
  have hi : Set.range i ⊆ Set.range W.ι := by
    rintro _ ⟨x,rfl⟩
    have hx : p (i x) ∈ C.val := by
      change p (i x) ∈ (C.val : Set S)
      rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply, ← C.property.range_fromSpec]
      exact Set.mem_range_self _
    exact ⟨⟨i x,hx⟩,rfl⟩
  let b := IsOpenImmersion.lift W.ι i hi
  have hb : b ≫ W.ι = i := IsOpenImmersion.lift_fac _ _ _
  have h₁ : a ≫ b = 𝟙 _ := by
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, hb, ha, Category.id_comp]
  have h₂ : b ≫ a = 𝟙 _ := by
    apply (cancel_mono i).mp
    rw [Category.assoc, ha, hb, Category.id_comp]
  exact ⟨⟨a,b,h₁,h₂⟩,ha⟩

include H K h in
private theorem extend [IsIso (pullback.snd q V.ι)] :
    ∃ f : X ⟶ Y, f ≫ q = p ∧ i ≫ f = j := by
  obtain ⟨e,he⟩ := chart_iso H
  have ht : (e.hom ≫ j) ≫ q = (p ⁻¹ᵁ C.val).ι ≫ p := by
    rw [Category.assoc, K.w, ← H.w, ← Category.assoc, he]
  obtain ⟨f,hf,hf'⟩ := actualLiftOverComplementIso p q C.val V h _ ht
  exact ⟨f,hf,(cancel_epi e.hom).mp (by rw [← Category.assoc, he, hf'])⟩

include H h in
private theorem unique [IsIso (pullback.snd p V.ι)] (f : X ⟶ X)
    (hf : f ≫ p = p) (hf' : i ≫ f = i) : f = 𝟙 _ := by
  obtain ⟨e,he⟩ := chart_iso H
  have ha : (p ⁻¹ᵁ C.val).ι ≫ f = (p ⁻¹ᵁ C.val).ι := by
    rw [← he, Category.assoc, hf']
  let D := p ⁻¹ᵁ V
  have hb : D.ι ≫ f = D.ι := by
    let v := p.resLE V D le_rfl
    have he' : D.ι ≫ p = v ≫ V.ι := (Scheme.Hom.resLE_comp_ι _ _).symm
    have hf'' : (D.ι ≫ f) ≫ p = v ≫ V.ι := by rw [Category.assoc,hf,he']
    have hk : pullback.lift _ _ hf'' = pullback.lift _ _ he' := by
      apply (cancel_mono (pullback.snd p V.ι)).mp
      rw [pullback.lift_snd, pullback.lift_snd]
    have hk' := congrArg (· ≫ pullback.fst p V.ι) hk
    rwa [pullback.lift_fst,pullback.lift_fst] at hk'
  let a := (⊤ : X.Opens).ι
  let _ : IsIso a := isIso_of_isOpenImmersion_of_opensRange_eq_top a (by simp [a])
  apply (cancel_epi a).mp
  rw [Category.comp_id]
  have hW : ⊤ ≤ (p ⁻¹ᵁ C.val) ⊔ D := fun x _ => h (show p x ∈ (⊤ : S.Opens) from trivial)
  apply actualTwoOpenComparison_ext le_top le_top hW
  · rw [Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι]
    exact ha
  · rw [Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι]
    exact hb

include H K h in
/-- An isomorphism over the common chart glues uniquely across the
locus on which both projections are isomorphisms. -/
theorem actualCommonChartComplementIso [IsIso (pullback.snd p V.ι)]
    [IsIso (pullback.snd q V.ι)] :
    ∃ e : X ≅ Y, e.hom ≫ q = p ∧ i ≫ e.hom = j := by
  obtain ⟨f,hf,hf'⟩ := extend H K V h
  obtain ⟨g,hg,hg'⟩ := extend K H V h
  have h₁ := unique H V h (f ≫ g) (by rw [Category.assoc,hg,hf])
    (by rw [← Category.assoc,hf',hg'])
  have h₂ := unique K V h (g ≫ f) (by rw [Category.assoc,hf,hg])
    (by rw [← Category.assoc,hg',hf'])
  exact ⟨⟨f,g,h₁,h₂⟩,hf,hf'⟩

end WP.AlgebraicGeometry.MarkedCurves
