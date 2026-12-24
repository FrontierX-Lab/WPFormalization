import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianEtalePointTest
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartIrreducibleImage

/-! Geometric tests for retaining an arbitrary ordered set of markings
on the same curve, including nonreduced changes of base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n m : ℕ} (i : Fin m ↪ Fin n)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

/-- No component has to be contracted after retaining the chosen markings. -/
abbrev StaysStable := HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i G)

/-- The selected automorphisms at one geometric point. -/
abbrev At {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ T) :=
  let P := actualPrestableSelectedMarks i G
  Finite (MarkedFamilyIso (pullback.snd P.projection y) (pullback.snd P.projection y)
    (fibreMarks P y) (fibreMarks P y))

private theorem finite_of_iso {X Y Z : Scheme.{0}} {p : X ⟶ Z} {q : Y ⟶ Z}
    {s : Fin m → (Z ⟶ X)} {t : Fin m → (Z ⟶ Y)} (e : MarkedFamilyIso p q s t)
    (h : Finite (MarkedFamilyIso q q t t)) : Finite (MarkedFamilyIso p p s s) :=
  Finite.of_injective e.automorphismEquiv e.automorphismEquiv.injective

theorem at_pullback_iff (v : V ⟶ T) {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ V) :
    At i (cartesianStableFamily G v) y ↔ At i G (y ≫ v) := by
  let P := actualPrestableSelectedMarks i G
  let e := iteratedCartesianMarkedIso P.projection v y P.marks P.section_eq
  exact ⟨finite_of_iso e.symm, finite_of_iso e⟩

theorem pull (h : StaysStable i G) (v : V ⟶ T) :
    StaysStable i (cartesianStableFamily G v) :=
  fun K _ _ y => (at_pullback_iff i G v y).mpr (h K (y ≫ v))

variable {q : T ⟶ ground} {p : S ⟶ ground} {F G} (C : MarkedChartSpan q p G F W)

private theorem left_mark (j : Fin n) :
    C.marks j ≫ C.leftCart.isoPullback.hom =
      cartesianMarks G.prestable.projection C.left G.prestable.marks
        G.prestable.section_eq j := by
  apply pullback.hom_ext
  · rw [Category.assoc,C.leftCart.isoPullback_hom_fst,C.leftMarks,cartesianMarks_fst]
  · rw [Category.assoc,C.leftCart.isoPullback_hom_snd,C.section_eq,cartesianMarks_snd]

private theorem right_mark (j : Fin n) :
    C.marks j ≫ C.rightCart.isoPullback.hom =
      cartesianMarks F.prestable.projection C.right F.prestable.marks
        F.prestable.section_eq j := by
  apply pullback.hom_ext
  · rw [Category.assoc,C.rightCart.isoPullback_hom_fst,C.rightMarks,cartesianMarks_fst]
  · rw [Category.assoc,C.rightCart.isoPullback_hom_snd,C.section_eq,cartesianMarks_snd]

/-- Any geometric point on the comparison identifies the selected stabilizers. -/
theorem stable_field (h : StaysStable i F)
    {K : Type} [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ W) :
    At i G (y ≫ C.left) := by
  let D := C.reindex y
  let e : MarkedFamilyIso (pullback.snd G.prestable.projection D.left)
      (pullback.snd F.prestable.projection D.right)
      (fibreMarks (actualPrestableSelectedMarks i G) D.left)
      (fibreMarks (actualPrestableSelectedMarks i F) D.right) := {
    iso := D.leftCart.isoPullback.symm ≪≫ D.rightCart.isoPullback
    hom_over := by rw [Iso.trans_hom,Category.assoc,D.rightCart.isoPullback_hom_snd,
      Iso.symm_hom,D.leftCart.isoPullback_inv_snd]
    marks := fun j => by
      change cartesianMarks G.prestable.projection D.left G.prestable.marks
        G.prestable.section_eq (i j) ≫ D.leftCart.isoPullback.inv ≫
          D.rightCart.isoPullback.hom =
        cartesianMarks F.prestable.projection D.right F.prestable.marks
          F.prestable.section_eq (i j)
      rw [← left_mark D,Category.assoc,Iso.hom_inv_id_assoc,right_mark] }
  exact finite_of_iso e (h K D.right)

theorem stable_of_image [LocallyOfFiniteType C.left] (h : StaysStable i F)
    {K : Type} [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ T)
    (hy : y (IsLocalRing.closedPoint K) ∈ Set.range C.left) :
    At i G y := by
  obtain ⟨z,hz⟩ := hy
  obtain ⟨w,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := C.left) (g := y)
    z (IsLocalRing.closedPoint K) hz
  let : Surjective (pullback.snd C.left y) := ⟨fun _ => ⟨w,Subsingleton.elim _ _⟩⟩
  obtain ⟨u,hu⟩ := exists_geometricPoint_lift (pullback.snd C.left y) K (𝟙 _)
  have H := stable_field i C h (u ≫ pullback.fst C.left y)
  rw [Category.assoc,pullback.condition,← Category.assoc,hu,Category.id_comp] at H
  exact H

private theorem field_factors {K A : Type} [Field K] [CommRing A]
    (I : Ideal A) (hI : I ^ 2 = ⊥)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)) :
    ∃ z : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (A ⧸ I)),
      z ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = y := by
  let u := Spec.preimage y
  have h : ∀ a ∈ I, u.hom a = 0 := by
    intro a ha
    have ha' := Ideal.pow_mem_pow ha 2
    rw [hI,Ideal.mem_bot] at ha'
    exact sq_eq_zero_iff.mp (by rw [← map_pow,ha',map_zero])
  refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I u.hom h)),?_⟩
  rw [← Spec.map_comp]
  apply Eq.trans _ (Spec.map_preimage y)
  exact congrArg Spec.map (CommRingCat.hom_ext (Ideal.Quotient.lift_comp_mk I u.hom h))

/-- The selected curve is stable throughout a square-zero extension as soon
as the comparison has a section over the quotient. -/
theorem stable_of_quotient (hF : StaysStable i F)
    {A : Type} [CommRing A] (I : Ideal A) (hI : I ^ 2 = ⊥)
    (s : Spec (CommRingCat.of A) ⟶ T) (x : Spec (CommRingCat.of (A ⧸ I)) ⟶ W)
    (hx : x ≫ C.left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ s) :
    StaysStable i (cartesianStableFamily G s) := by
  intro K _ _ y
  obtain ⟨z,hz⟩ := field_factors I hI y
  have h := stable_field i C hF (z ≫ x)
  rw [Category.assoc,hx,← Category.assoc,hz] at h
  exact (at_pullback_iff i G s y).mpr h

/-- Étaleness of a represented chart on all locally Noetherian tests
follows from the comparisons on the selected stable locus. -/
theorem etale_of_selected [IsLocallyNoetherian T] [LocallyOfFinitePresentation C.left]
    (hc : C.Universal) (hF : StaysStable i F)
    (h : ∀ {X : Scheme.{0}} [IsLocallyNoetherian X] (s : X ⟶ T),
      StaysStable i (cartesianStableFamily G s) →
      ∃ (U : Scheme.{0}) (D : MarkedChartSpan (s ≫ q) p
        (cartesianStableFamily G s) F U), D.Universal ∧ Etale D.left) :
    Etale C.left := by
  apply EtaleTest.etale_of_noetherianCondition
  intro A _ _ I hI s x hx U u v hu
  let : IsLocallyNoetherian (Spec (CommRingCat.of A)) :=
    isLocallyNoetherian_Spec.mpr (inferInstanceAs (IsNoetherianRing A))
  obtain ⟨Y,D,hd,he⟩ := h s (stable_of_quotient i C hF I hI s x hx)
  obtain ⟨k,hk⟩ := C.universal_pullback_left s D hc hd
  have hp : Etale (pullback.snd C.left s) := by
    rw [← hk.isoPullback_inv_snd]
    infer_instance
  rw [← hu.isoPullback_hom_snd]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
