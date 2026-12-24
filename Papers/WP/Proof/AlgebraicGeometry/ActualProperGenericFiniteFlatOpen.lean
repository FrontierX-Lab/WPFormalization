import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineGenericFlatRestriction
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! A proper map with finite generic fibre is finite flat of one rank
on an actual affine open neighbourhood of the generic point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

universe u

/-- Recover a finite flat restriction of the original proper morphism.
The displayed square is Cartesian over the original target. -/
theorem exists_actualProperGenericFiniteFlatOpen {X Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsProper f]
    (h : (f ⁻¹' {genericPoint Y}).Finite) (hNonempty : (f ⁻¹' {genericPoint Y}).Nonempty) :
    ∃ (U P : Scheme.{u}) (j : U ⟶ Y) (i : P ⟶ X) (g : P ⟶ U) (d : ℕ),
      IsAffine U ∧ IsOpenImmersion j ∧ genericPoint Y ∈ Set.range j ∧
      IsPullback g i j f ∧ IsFinite g ∧ Flat g ∧ 0 < d ∧ ∀ u, g.finrank u = d := by
  obtain ⟨V, hV, hFin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f _ h
  let v : V.toScheme := ⟨genericPoint Y, hV⟩
  let : Nonempty V := ⟨v⟩
  obtain ⟨W, hW, hWv, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := V.toScheme) (U := ⊤) (x := v) (by simp)
  let F₀ := f ∣_ V
  let F := F₀ ∣_ W
  let Wsrc := (F₀ ⁻¹ᵁ W).toScheme
  let : Nonempty W := ⟨⟨v, hWv⟩⟩
  let : IsAffine W.toScheme := hW
  let : IsFinite F₀ := hFin
  let : IsFinite F := inferInstanceAs (IsFinite (F₀ ∣_ W))
  let : IsAffine Wsrc := isAffine_of_isAffineHom F
  let R := Γ(W.toScheme, ⊤)
  let A := Γ(Wsrc, ⊤)
  let : Algebra R A := F.appTop.hom.toAlgebra
  let : IsDomain R := inferInstanceAs (IsDomain Γ(W.toScheme, ⊤))
  let : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W.toScheme⟩
  let : Module.Finite R A := F.finite_appTop
  obtain ⟨r, _, hg, hFinite, hFlat, hRank⟩ :=
    exists_actualFiniteAffineGenericFlatRestriction R A
  let U := Spec (CommRingCat.of (Localization.Away r))
  let ja : U ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))
  let fa : Spec A ⟶ Spec R := Spec.map F.appTop
  let P := pullback ja fa
  let g := pullback.fst ja fa
  let k := ja ≫ W.toScheme.isoSpec.inv
  let b := pullback.snd ja fa ≫ Wsrc.isoSpec.inv
  let j := (k ≫ W.ι) ≫ V.ι
  let i := (b ≫ (F₀ ⁻¹ᵁ W).ι) ≫ (f ⁻¹ᵁ V).ι
  have ha : IsPullback g b k F := by
    apply (IsPullback.of_hasPullback ja fa).of_iso
      (Iso.refl P) (Iso.refl U) Wsrc.isoSpec.symm W.toScheme.isoSpec.symm
    · change g ≫ 𝟙 U = 𝟙 P ≫ g
      rw [Category.comp_id, Category.id_comp]
    · change b = 𝟙 P ≫ b
      exact (Category.id_comp b).symm
    · simp [k]
    · exact Scheme.isoSpec_inv_naturality F
  have hFull : IsPullback g i j f :=
    (ha.paste_vert (isPullback_morphismRestrict F₀ W)).paste_vert
      (isPullback_morphismRestrict f V)
  let : IsOpenImmersion ja := Scheme.isOpenImmersion_SpecMap_localizationAway (R := R) r
  have hj : IsOpenImmersion j := by
    change IsOpenImmersion (((ja ≫ W.toScheme.isoSpec.inv) ≫ W.ι) ≫ V.ι)
    infer_instance
  obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp hg
  have hja : ja x = genericPoint (Spec R) := hx
  have hWη := genericPoint_eq_of_isOpenImmersion W.toScheme.isoSpec.inv
  have hVη := genericPoint_eq_of_isOpenImmersion W.ι
  have hYη := genericPoint_eq_of_isOpenImmersion V.ι
  have hη : genericPoint Y ∈ Set.range j := by
    refine ⟨x, ?_⟩
    change V.ι (W.ι (W.toScheme.isoSpec.inv (ja x))) = genericPoint Y
    rw [hja, hWη, hVη, hYη]
  obtain ⟨x₀, hx₀⟩ := hNonempty
  obtain ⟨y₀, hy₀⟩ := hη
  have hx₀' : f x₀ = genericPoint Y := hx₀
  obtain ⟨z, _, _⟩ :=
    Scheme.exists_preimage_of_isPullback hFull y₀ x₀ (hy₀.trans hx₀'.symm)
  let : IsFinite g := hFinite
  let : Flat g := hFlat
  let d := Module.finrank (FractionRing R) (TensorProduct R (FractionRing R) A)
  have hRank' (u : U) : g.finrank u = d := hRank u
  have hd : 0 < d := by
    rw [← hRank' (g z)]
    exact g.one_le_finrank_map z
  exact ⟨U, P, j, i, g, d, inferInstance, hj, ⟨y₀, hy₀⟩, hFull, hFinite, hFlat, hd, hRank'⟩

end WP.AlgebraicGeometry
