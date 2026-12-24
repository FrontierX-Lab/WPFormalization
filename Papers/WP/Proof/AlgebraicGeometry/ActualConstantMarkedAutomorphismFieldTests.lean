import Papers.WP.Proof.AlgebraicGeometry.ActualConstantSchemeFieldSectionTests
import Papers.WP.Proof.AlgebraicGeometry.ActualConstantSchemeMorphismBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualSeparatedMorphismSectionTests

/-! Restrict an actual projective automorphism to the same original marked curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K D : Type} [Field K] [CommRing D] [Algebra K D]
    {X P : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (p : P ⟶ Spec (CommRingCat.of K))

private abbrev aD := Spec.algebraMap K D
private abbrev XD := pullback (aD (K := K) (D := D)) q
private abbrev PD := pullback (aD (K := K) (D := D)) p

private abbrev testMap (t : D →ₐ[K] K) := Spec.map (CommRingCat.ofHom t.toRingHom)

private theorem testMap_over (t : D →ₐ[K] K) :
    testMap t ≫ aD (K := K) (D := D) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext t.commutes)

private theorem testMap_sections {ι : Type} (u : ι → D →ₐ[K] K)
    (h : ∀ d, (∀ j, u j d = 0) → d = 0) :
    ActualSchemeSectionTests (fun j => testMap (u j)) := by
  apply actualAffineSchemeSectionTests_of_appTop
  intro w hw
  let e := Scheme.ΓSpecIso (CommRingCat.of D)
  apply e.commRingCatIsoToRingEquiv.injective
  rw [map_zero]
  apply h
  intro j
  have hn := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (u j).toRingHom)) w
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((testMap (u j)).appTop w) =
    u j (e.hom w) at hn
  rw [hw j, map_zero] at hn
  exact hn.symm

private theorem fieldTest_morphism (i : X ⟶ P) (hi : i ≫ p = q) (t : D →ₐ[K] K) :
    actualConstantSchemeFieldTest q t ≫ actualConstantSchemeMorphism (D := D) i hi =
      i ≫ actualConstantSchemeFieldTest p t := by
  apply pullback.hom_ext
  · simp only [Category.assoc, actualConstantSchemeMorphism_fst,
      actualConstantSchemeFieldTest, pullback.lift_fst]
    rw [← Category.assoc i p, hi]
  · simp only [Category.assoc, actualConstantSchemeMorphism_snd,
      actualConstantSchemeFieldTest, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.comp_id, Category.id_comp]

private theorem fieldTest_section (s : Spec (CommRingCat.of K) ⟶ X)
    (hs : s ≫ q = 𝟙 _) (t : D →ₐ[K] K) :
    testMap t ≫ actualConstantSchemeSection (D := D) s hs =
      s ≫ actualConstantSchemeFieldTest q t := by
  apply pullback.hom_ext
  · simp only [Category.assoc, actualConstantSchemeSection_fst, Category.comp_id,
      actualConstantSchemeFieldTest, pullback.lift_fst]
    rw [← Category.assoc s q, hs, Category.id_comp]
  · simp only [Category.assoc, actualConstantSchemeSection_snd,
      actualConstantSchemeFieldTest, pullback.lift_snd, Category.comp_id]
    rw [← Category.assoc, testMap_over, Category.id_comp]

set_option maxHeartbeats 1800000 in
-- The two directions are lifted through the same closed immersion before checking the marks.
/-- The universal ambient automorphism restricts to the original marked curve
whenever a jointly detecting set of parameter points acts on that same marked curve. -/
theorem exists_actualConstantMarkedAutomorphismOfFieldTests [IsSeparated q]
    (i : X ⟶ P) [IsClosedImmersion i] (hi : i ≫ p = q)
    (C : X.OpenCover) (A : C.I₀ → Type)
    [∀ j, CommRing (A j)] [∀ j, IsDomain (A j)] [∀ j, Algebra K (A j)]
    (e : ∀ j, C.X j ≅ Spec (CommRingCat.of (A j)))
    (he : ∀ j, C.f j ≫ q = (e j).hom ≫ Spec.algebraMap K (A j))
    {ι κ : Type} (u : ι → D →ₐ[K] K) (h : ∀ d, (∀ j, u j d = 0) → d = 0)
    (s : κ → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ k, s k ≫ q = 𝟙 _)
    (a : PD (D := D) p ≅ PD (D := D) p)
    (ha : a.hom ≫ pullback.fst aD p = pullback.fst aD p)
    (b : ι → (X ≅ X)) (hb : ∀ j k, s k ≫ (b j).hom = s k)
    (heval : ∀ j, (b j).hom ≫ i ≫ actualConstantSchemeFieldTest p (u j) =
      i ≫ actualConstantSchemeFieldTest p (u j) ≫ a.hom) :
    ∃ v : XD (D := D) q ≅ XD (D := D) q,
      v.hom ≫ pullback.fst aD q = pullback.fst aD q ∧
      v.hom ≫ actualConstantSchemeMorphism (D := D) i hi =
        actualConstantSchemeMorphism (D := D) i hi ≫ a.hom ∧
      ∀ k, actualConstantSchemeSection (D := D) (s k) (hs k) ≫ v.hom =
        actualConstantSchemeSection (D := D) (s k) (hs k) := by
  let r := actualConstantSchemeMorphism (D := D) i hi
  let m (j : ι) := actualConstantSchemeFieldTest (D := D) q (u j)
  let e₀ (j : ι) := (b j).hom ≫ m j
  let e₁ (j : ι) := (b j).inv ≫ m j
  have hr (j : ι) : m j ≫ r = i ≫ actualConstantSchemeFieldTest p (u j) :=
    fieldTest_morphism q p i hi (u j)
  have hf (j : ι) : e₀ j ≫ r = m j ≫ r ≫ a.hom := by
    calc
      e₀ j ≫ r = (b j).hom ≫ i ≫ actualConstantSchemeFieldTest p (u j) := by
        dsimp only [e₀]
        rw [Category.assoc, hr]
      _ = i ≫ actualConstantSchemeFieldTest p (u j) ≫ a.hom := heval j
      _ = m j ≫ r ≫ a.hom := by rw [← Category.assoc, ← hr, Category.assoc]
  have hg (j : ι) : e₁ j ≫ r = m j ≫ r ≫ a.inv := by
    apply (cancel_mono a.hom).mp
    calc
      (e₁ j ≫ r) ≫ a.hom = (b j).inv ≫ (m j ≫ r ≫ a.hom) := by
        simp only [e₁, Category.assoc]
      _ = m j ≫ r := by
        rw [← hf]
        dsimp only [e₀]
        rw [Category.assoc, Iso.inv_hom_id_assoc]
      _ = (m j ≫ r ≫ a.inv) ≫ a.hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let : IsClosedImmersion r := actualConstantSchemeMorphism_isClosedImmersion i hi
  have hm : ActualSchemeSectionTests m := actualConstantSchemeFieldTest_sections q C A e he u h
  let v := actualClosedImmersion_restrictIsoOfSectionTests m hm r a e₀ e₁ hf hg
  have hvr : v.hom ≫ r = r ≫ a.hom :=
    actualClosedImmersion_restrictIsoOfSectionTests_hom m hm r a e₀ e₁ hf hg
  have hrfst : r ≫ pullback.fst aD p = pullback.fst aD q :=
    actualConstantSchemeMorphism_fst i hi
  have hground : v.hom ≫ pullback.fst aD q = pullback.fst aD q := by
    calc
      v.hom ≫ pullback.fst aD q = (v.hom ≫ r) ≫ pullback.fst aD p := by
        rw [Category.assoc, hrfst]
      _ = pullback.fst aD q := by rw [hvr, Category.assoc, ha, hrfst]
  refine ⟨v, hground, hvr, fun k => ?_⟩
  let sk := actualConstantSchemeSection (D := D) (s k) (hs k)
  have hv (j : ι) : m j ≫ v.hom = e₀ j := by
    apply (cancel_mono r).mp
    rw [Category.assoc, hvr, hf]
  have hmk (j : ι) : testMap (u j) ≫ sk = s k ≫ m j := fieldTest_section q (s k) (hs k) (u j)
  refine actualSeparatedMorphism_eq_of_sectionTests (pullback.fst aD q)
    (fun j => testMap (u j)) (testMap_sections u h) ?_ fun j => ?_
  · rw [Category.assoc, hground]
  · calc
      testMap (u j) ≫ sk ≫ v.hom = s k ≫ m j ≫ v.hom := by
        rw [← Category.assoc, hmk, Category.assoc]
      _ = (s k ≫ (b j).hom) ≫ m j := by rw [hv, Category.assoc]
      _ = testMap (u j) ≫ sk := by rw [hb, hmk]

end WP.AlgebraicGeometry.MarkedCurves
