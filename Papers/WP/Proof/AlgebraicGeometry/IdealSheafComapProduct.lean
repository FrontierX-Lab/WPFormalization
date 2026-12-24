import Papers.WP.Proof.Geometry.Node.OriginalMarkedQuadraticTransitions

/-! Pullback of actual scheme ideal sheaves preserves products. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.OriginalMarkedCartier

namespace WP.AlgebraicGeometry

private theorem idealComapMul_equiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I J : Ideal S) :
    (I * J).comap e.toRingHom = I.comap e.toRingHom * J.comap e.toRingHom := by
  apply (Ideal.relIsoOfBijective e.toRingHom e.bijective).symm.injective
  change ((I * J).comap e.toRingHom).map e.toRingHom =
    (I.comap e.toRingHom * J.comap e.toRingHom).map e.toRingHom
  rw [Ideal.map_mul e.toRingHom, Ideal.map_comap_of_surjective e.toRingHom e.surjective (I * J),
    Ideal.map_comap_of_surjective e.toRingHom e.surjective I,
    Ideal.map_comap_of_surjective e.toRingHom e.surjective J]

private theorem comapIdealMul_open {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (I J : Y.IdealSheafData) : (I * J).comap f = I.comap f * J.comap f := by
  apply Scheme.IdealSheafData.ext
  funext U
  let V : Y.affineOpens := ⟨f ''ᵁ U, U.property.image_of_isOpenImmersion f⟩
  have h := idealComapMul_equiv ((f.appIso U).symm.commRingCatIsoToRingEquiv) (I.ideal V) (J.ideal V)
  simp only [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Pi.mul_apply]
  exact h

private abbrev S (R : Type) [CommRing R] := Spec (CommRingCat.of R)

private def specIdeal {R : Type} [CommRing R] (I : Ideal R) : (S R).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker

private theorem specIdeal_top {R : Type} [CommRing R] (I : Ideal R) :
    (specIdeal I).ideal ⟨⊤, isAffineOpen_top _⟩ =
      I.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom := by
  rw [specIdeal, specMap_kernel_top]
  exact congrArg (fun J : Ideal R => J.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom) Ideal.mk_ker

private theorem specIdeal_mul {R : Type} [CommRing R] (I J : Ideal R) :
    specIdeal (I * J) = specIdeal I * specIdeal J := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  let U : (S R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  change (specIdeal (I * J)).ideal U = (specIdeal I).ideal U * (specIdeal J).ideal U
  simp only [U, specIdeal_top]
  exact idealComapMul_equiv ((Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv) I J

private theorem exists_specIdeal {R : Type} [CommRing R] (I : (S R).IdealSheafData) :
    ∃ J : Ideal R, I = specIdeal J := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv
  let J := (I.ideal ⟨⊤, isAffineOpen_top _⟩).map e.toRingHom
  refine ⟨J, Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  rw [specIdeal_top]
  let U : (S R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  change I.ideal U = ((I.ideal U).map e.toRingHom).comap e.toRingHom
  exact (Ideal.comap_map_of_bijective e.toRingHom e.bijective).symm

private theorem comapIdealMul_Spec {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (I J : (S R).IdealSheafData) :
    (I * J).comap (Spec.map (CommRingCat.ofHom f)) =
      I.comap (Spec.map (CommRingCat.ofHom f)) * J.comap (Spec.map (CommRingCat.ofHom f)) := by
  obtain ⟨I, rfl⟩ := exists_specIdeal I
  obtain ⟨J, rfl⟩ := exists_specIdeal J
  rw [← specIdeal_mul]
  change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I * J)))).ker.comap _ = _
  rw [specQuotient_kernel_comap, Ideal.map_mul]
  change specIdeal (I.map f * J.map f) = _
  rw [specIdeal_mul]
  exact congrArg₂ (· * ·) (specQuotient_kernel_comap I f).symm (specQuotient_kernel_comap J f).symm

private theorem comapIdealMul_affine {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (I J : Y.IdealSheafData) : (I * J).comap f = I.comap f * J.comap f := by
  let e := X.isoSpec
  let d := Y.isoSpec
  obtain ⟨p, hp⟩ := Spec.map_surjective (e.inv ≫ f ≫ d.hom)
  have hfac : Spec.map (CommRingCat.ofHom p.hom) ≫ d.inv = e.inv ≫ f := by
    change Spec.map p ≫ d.inv = _
    simp only [hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hm := comapIdealMul_Spec p.hom (I.comap d.inv) (J.comap d.inv)
  rw [← comapIdealMul_open d.inv, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hfac,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_comp, ← comapIdealMul_open e.inv] at hm
  have he := congrArg (fun K => K.comap e.hom) hm
  simpa only [← Scheme.IdealSheafData.comap_comp, ← Category.assoc, Iso.hom_inv_id,
    Category.id_comp, Scheme.IdealSheafData.comap_id] using he

/-- Pullback of a product of true ideal sheaves is the product of the
pulled-back ideal sheaves on the original source scheme. -/
theorem idealSheafComap_mul {X Y : Scheme.{0}} (f : X ⟶ Y)
    (I J : Y.IdealSheafData) : (I * J).comap f = I.comap f * J.comap f := by
  classical
  have hloc (x : X) : ∃ (U : Y.affineOpens) (V : X.affineOpens),
      x ∈ V.val ∧ V.val ≤ f ⁻¹ᵁ U.val := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
    have hx' : x ∈ f ⁻¹ᵁ U := hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx' (f ⁻¹ᵁ U).isOpen
    exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hxV, hVU⟩
  choose U V hx hVU using hloc
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top V
  · exact top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  · intro x
    let w : (V x).val.toScheme ⟶ X := (V x).val.ι
    let u : (U x).val.toScheme ⟶ Y := (U x).val.ι
    let : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion (V x).val.ι)
    let : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion (U x).val.ι)
    have hre : Set.range (w ≫ f) ⊆ Set.range u := by
      rintro _ ⟨b, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hVU x b.property
    let q := IsOpenImmersion.lift u (w ≫ f) hre
    have hq : q ≫ u = w ≫ f := IsOpenImmersion.lift_fac _ _ _
    let : IsAffine (V x).val.toScheme := (V x).property
    let : IsAffine (U x).val.toScheme := (U x).property
    have he := comapIdealMul_affine q (I.comap u) (J.comap u)
    rw [← comapIdealMul_open u, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hq,
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, ← comapIdealMul_open w] at he
    have ht := congrArg (fun K => K.ideal ⟨⊤, isAffineOpen_top _⟩) he
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion _ w _,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion _ w _] at ht
    have hV : (⟨w ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion w⟩ : X.affineOpens) = V x :=
      Subtype.ext ((w.image_top_eq_opensRange).trans (V x).val.opensRange_ι)
    have h := Ideal.comap_injective_of_surjective (w.appIso ⊤).inv.hom
      (ConcreteCategory.bijective_of_isIso _).2 ht
    exact (congrArg (fun W : X.affineOpens =>
      ((I * J).comap f).ideal W = (I.comap f * J.comap f).ideal W) hV).mp h

end WP.AlgebraicGeometry
