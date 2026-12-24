import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! A graded map surjective in sufficiently high degrees induces a morphism of the literal
projective spectra. Powers of positive homogeneous elements give the relevant points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Graded HomogeneousIdeal HomogeneousLocalization
open ProjectiveSpectrum Proj TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf

namespace WP.AlgebraicGeometry

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B]
    {G : ℕ → Submodule R A} {H : ℕ → Submodule S B} [GradedRing G] [GradedRing H]
    (f : G →+*ᵍ H) (N : ℕ)
    (h : ∀ n, N ≤ n → Function.Surjective
      (fun x : G n => (⟨f x, f.map_mem x.property⟩ : H n)))

include h in
private theorem highComap_avoids_irrelevant (p : ProjectiveSpectrum H) :
    ¬ HomogeneousIdeal.irrelevant G ≤ p.asHomogeneousIdeal.comap f := by
  intro hG
  apply p.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro d hd b hb
  let m := N + 1
  have hN : N ≤ m • d := by
    change N ≤ (N + 1) * d
    exact (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ hd)
  let t : H (m • d) := ⟨b ^ m, SetLike.pow_mem_graded m hb⟩
  obtain ⟨a, ha⟩ := h (m • d) hN t
  have hfa : f (a : A) = b ^ m := congrArg (fun x : H (m • d) => (x : B)) ha
  have hm : 0 < m • d := Nat.mul_pos (Nat.succ_pos N) hd
  have haG := HomogeneousIdeal.mem_irrelevant_of_mem G hm a.property
  have hap : f (a : A) ∈ p.asHomogeneousIdeal.toIdeal := hG haG
  rw [hfa] at hap
  exact p.isPrime.mem_of_pow_mem m hap

private def highComapPoint (p : ProjectiveSpectrum H) : ProjectiveSpectrum G where
  asHomogeneousIdeal := p.asHomogeneousIdeal.comap f
  isPrime := p.isPrime.comap f
  not_irrelevant_le := highComap_avoids_irrelevant f N h p

private def highComap : C(ProjectiveSpectrum H, ProjectiveSpectrum G) where
  toFun := highComapPoint f N h
  continuous_toFun := by
    simp_rw [continuous_iff_isClosed, isClosed_iff_zeroLocus, exists_imp, forall_eq_apply_imp_iff]
    intro T
    refine ⟨f '' T, ?_⟩
    ext p
    simp only [Set.mem_preimage, mem_zeroLocus, Set.image_subset_iff, highComapPoint,
      HomogeneousIdeal.coe_comap]

private def highComapSectionsFun
    (U : Opens (ProjectiveSpectrum G)) (V : Opens (ProjectiveSpectrum H))
    (hUV : V.1 ⊆ highComap f N h ⁻¹' U.1)
    (s : ∀ x : U, AtPrime G x.1.1.1) (y : V) : AtPrime H y.1.1.1 :=
  localRingHom f _ y.1.1.1 rfl (s ⟨highComapPoint f N h y.1, hUV y.2⟩)

private theorem highComapSections_locallyFraction
    (U : Opens (ProjectiveSpectrum G)) (V : Opens (ProjectiveSpectrum H))
    (hUV : V.1 ⊆ highComap f N h ⁻¹' U.1)
    (s : ∀ x : U, AtPrime G x.1.1.1) (hs : (isLocallyFraction G).pred s) :
    (isLocallyFraction H).pred (highComapSectionsFun f N h U V hUV s) := by
  rintro ⟨p, hpV⟩
  rcases hs ⟨highComapPoint f N h p, hUV hpV⟩ with ⟨W, m, iWU, i, a, b, hb, hFraction⟩
  refine ⟨W.comap (highComap f N h) ⊓ V, ⟨m, hpV⟩, Opens.infLERight _ _, i,
    f.gradedAddHom i a, f.gradedAddHom i b, fun ⟨_, ⟨hqW, _⟩⟩ => hb ⟨_, hqW⟩,
    fun ⟨q, ⟨hqW, hqV⟩⟩ => ?_⟩
  ext
  specialize hFraction ⟨_, hqW⟩
  change s ⟨highComapPoint f N h q, hUV hqV⟩ = _ at hFraction
  simp [highComapSectionsFun, hFraction]

private def highComapSections
    (U : Opens (ProjectiveSpectrum G)) (V : Opens (ProjectiveSpectrum H))
    (hUV : V.1 ⊆ highComap f N h ⁻¹' U.1) :
    (Proj.structureSheaf G).1.obj (.op U) →+* (Proj.structureSheaf H).1.obj (.op V) where
  toFun s := ⟨highComapSectionsFun f N h U V hUV s.1,
    highComapSections_locallyFraction f N h U V hUV s.1 s.2⟩
  map_one' := by ext; simp [highComapSectionsFun]
  map_zero' := by ext; simp [highComapSectionsFun]
  map_add' x y := by ext; simp [highComapSectionsFun]
  map_mul' x y := by ext; simp [highComapSectionsFun]

private def highSheafedMap : Proj.toSheafedSpace H ⟶ Proj.toSheafedSpace G where
  hom :=
    { base := TopCat.ofHom (highComap f N h)
      c := { app U := CommRingCat.ofHom (highComapSections f N h _ _ Set.Subset.rfl) } }

private theorem highGermMapSection {p : ProjectiveSpectrum H}
    (c : NumDenSameDeg G (highComap f N h p).asHomogeneousIdeal.toIdeal.primeCompl) :
    (Proj.toSheafedSpace H).presheaf.germ
      ((Opens.map (highSheafedMap f N h).hom.base).obj _) p (mem_basicOpen_den _ _ _)
      ((highSheafedMap f N h).hom.c.app _ (sectionInBasicOpen G _ c)) =
    (Proj.toSheafedSpace H).presheaf.germ
      (ProjectiveSpectrum.basicOpen _ (f c.den)) p c.4
      (sectionInBasicOpen H p (c.map f le_rfl)) := rfl

private theorem highMapStalk (p : ProjectiveSpectrum H) :
    (stalkIso G (highComap f N h p)).hom ≫
      CommRingCat.ofHom (localRingHom f _ _ rfl) ≫ (stalkIso H p).inv =
        (highSheafedMap f N h).hom.stalkMap p := by
  rw [← Iso.eq_inv_comp, Iso.comp_inv_eq]
  ext : 1
  simp only [CommRingCat.hom_ofHom, stalkIso, RingEquiv.toCommRingCatIso_inv,
    RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_comp]
  ext x : 2
  obtain ⟨c, rfl⟩ := x.mk_surjective
  simp only [val_localRingHom, val_mk, RingHom.comp_apply,
    GradedRingHom.toRingHom_eq_toRingHom, Localization.localRingHom_mk,
    GradedRingHom.coe_toRingHom]
  erw [stalkIso'_symm_mk]
  erw [PresheafedSpace.stalkMap_germ_apply]
  erw [highGermMapSection, stalkIso'_germ]
  simp

/-- The literal projective-spectrum map induced by eventual surjectivity on homogeneous pieces. -/
def gradedProjMapOfHighPieces : Proj H ⟶ Proj G where
  __ := (highSheafedMap f N h).hom
  prop p := .mk fun x hx => by
    rw [← highMapStalk f N h] at hx
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply] at hx
    have : IsLocalHom (stalkIso H p).inv.hom := isLocalHom_of_isIso _
    replace hx := (isUnit_map_iff _ _).mp hx
    replace hx := IsLocalHom.map_nonunit _ hx
    have : IsLocalHom (stalkIso G (highComap f N h p)).hom.hom := isLocalHom_of_isIso _
    exact (isUnit_map_iff _ _).mp hx

/-- The same morphism pulls back each literal positive standard open by the graded map. -/
theorem gradedProjMapOfHighPieces_preimage_basicOpen (s : A) :
    gradedProjMapOfHighPieces f N h ⁻¹ᵁ Proj.basicOpen G s = Proj.basicOpen H (f s) := rfl

private theorem highOpenι_comp (s : A) :
    (Proj.basicOpen H (f s)).ι ≫ gradedProjMapOfHighPieces f N h =
      (gradedProjMapOfHighPieces f N h).resLE _ _ le_rfl ≫ (Proj.basicOpen G s).ι := by
  simp [gradedProjMapOfHighPieces_preimage_basicOpen]

@[reassoc]
private theorem highAwayToSection_comp_appLE {d : ℕ} {s : A} (hs : s ∈ G d) :
    AlgebraicGeometry.Proj.awayToSection G s ≫ Scheme.Hom.appLE (gradedProjMapOfHighPieces f N h)
      (Proj.basicOpen G s) (Proj.basicOpen H (f s)) (by rfl) =
    CommRingCat.ofHom (Away.map f s) ≫ AlgebraicGeometry.Proj.awayToSection H (f s) := by
  ext x
  obtain ⟨n, x, hx, rfl⟩ := x.mk_surjective _ hs
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom,
    Away.map_mk]
  refine Subtype.ext (funext fun p => ?_)
  change HomogeneousLocalization.mk _ = HomogeneousLocalization.mk _
  ext
  simp

/-- On each original standard open the literal graded morphism is the spectrum of
the degree-zero localization map. -/
theorem gradedProjMapOfHighPieces_awayι_comp {d : ℕ} (hd : 0 < d) {s : A} (hs : s ∈ G d) :
    Proj.awayι H (f s) (f.map_mem hs) hd ≫ gradedProjMapOfHighPieces f N h =
      Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Proj.awayι G s hs hd := by
  rw [Proj.awayι, Proj.awayι, Category.assoc, highOpenι_comp,
    ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  refine ext_to_Spec ((cancel_mono (Proj.basicOpen H (f s)).topIso.hom).mp ?_)
  simpa [Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec_app_top] using
    highAwayToSection_comp_appLE f N h hs

end WP.AlgebraicGeometry
