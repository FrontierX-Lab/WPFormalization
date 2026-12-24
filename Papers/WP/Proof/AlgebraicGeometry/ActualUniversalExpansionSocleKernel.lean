import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSocleChart
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionArtinKernel

/-! The kernel of the expansion gives a marked, vertical infinitesimal displacement.
It vanishes off the exceptional fibre even for a nonreduced test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem fixedOnOpen {X Y W : Scheme.{0}} (d : X ⟶ Y) (a : X ⟶ X) (ha : a ≫ d = d)
    (V : Y.Opens) [IsIso (d ∣_ V)] (i : W ⟶ X) (hi : ∀ z, d (i z) ∈ V) :
    i ≫ a = i := by
  have hr : Set.range (i ≫ d) ⊆ Set.range V.ι := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨d (i z), hi z⟩, rfl⟩
  let t := IsOpenImmersion.lift V.ι (i ≫ d) hr
  have h : i ≫ d = t ≫ V.ι := (IsOpenImmersion.lift_fac _ _ _).symm
  have h' : (i ≫ a) ≫ d = t ≫ V.ι := by rw [Category.assoc, ha, h]
  let H := (isPullback_morphismRestrict d V).flip
  let v := H.lift i t h
  let w := H.lift (i ≫ a) t h'
  have hv : v ≫ (d ∣_ V) = t := H.lift_snd _ _ _
  have hw : w ≫ (d ∣_ V) = t := H.lift_snd _ _ _
  have e : w = v := (cancel_mono (d ∣_ V)).mp (hw.trans hv.symm)
  have ew : w ≫ (d ⁻¹ᵁ V).ι = i ≫ a := H.lift_fst _ _ _
  rw [← ew, e]
  exact H.lift_fst _ _ _

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S)

private abbrev E := actualMarkedFamilyOfUniversalSection F s
private abbrev u := (E F s).prestable.projection
private abbrev p := F.prestable.projection
private abbrev q := pullback.snd (p F) (p F)
private abbrev d := actualPullbackUniversalSectionContraction F s
private abbrev c := actualUniversalExpansionToOriginal F s
private abbrev back := (iteratedPullbackIso (p F) (p F) s).hom ≫ pullback.fst (p F) (s ≫ p F)

variable (a : E F s ⟶ E F s) (ha : a.iso.hom ≫ c F s = c F s)

include hs ha in
/-- Any point of the expanded family with values in a scheme, even a thickening,
is fixed by the kernel if its contraction misses the supplied section. -/
theorem actualUniversalExpansion_kernel_fixed_off_section {W : Scheme.{0}}
    (i : W ⟶ (E F s).prestable.curve) (hi : ∀ z, c F s (i z) ∉ Set.range s) :
    i ≫ a.iso.hom = i := by
  let _ : IsIso (s ≫ p F) := by rw [show s ≫ p F = 𝟙 S from hs]; infer_instance
  let _ : IsIso (back F s) := by unfold back; infer_instance
  have hc : c F s = d F s ≫ back F s := Category.assoc _ _ _
  have hd : a.iso.hom ≫ d F s = d F s := by
    apply (cancel_mono (back F s)).mp
    rw [Category.assoc, ← hc, ha]
  have hm : actualPullbackUniversalOriginalSection F s ≫ back F s = s := by
    rw [← actualPullbackUniversalSectionContraction_mark, Category.assoc,
      ← show c F s = actualPullbackUniversalSectionContraction F s ≫ back F s from hc]
    exact actualUniversalExpansionToOriginal_mark F s
  let V := pullback.fst (q F) s ⁻¹ᵁ markingSupportComplement (pullback.diagonal (p F)).ker
  let _ : IsIso (d F s ∣_ V) := actualPullbackUniversalSectionContraction_off_mark_isIso F s
  apply fixedOnOpen (d F s) a.iso.hom hd V i
  intro z hz
  obtain ⟨t, ht⟩ := (actualPullbackUniversalOriginalSection_mem_support_iff F s _).mp hz
  apply hi z
  refine ⟨t, ?_⟩
  have e := congrArg (fun f : S ⟶ F.prestable.curve => f t) hm
  rw [hc]
  exact e.symm.trans (congrArg (fun z => back F s z) ht)

private abbrev G {T : Scheme.{0}} (y : T ⟶ S) := cartesianStableFamily (E F s) y
private abbrev b {T : Scheme.{0}} (y : T ⟶ S) := (cartesianStableFamilyFunctor y).map a
private abbrev r {T : Scheme.{0}} (y : T ⟶ S) := pullback.fst (u F s) y

include hs ha in
/-- The fixed-open assertion remains true for the original arrow after any base change. -/
theorem actualUniversalExpansion_kernel_pulled_fixed_off_section {T W : Scheme.{0}}
    (y : T ⟶ S) (j : W ⟶ (G F s y).prestable.curve)
    (hj : ∀ z, c F s (r F s y (j z)) ∉ Set.range s) :
    j ≫ (b F s a y).iso.hom = j := by
  have he : (b F s a y).iso.hom ≫ r F s y = r F s y ≫ a.iso.hom :=
    a.cartesian_hom_fst y (E F s).prestable.section_eq (E F s).prestable.section_eq
  apply pullback.hom_ext
  · change (j ≫ (b F s a y).iso.hom) ≫ r F s y = _
    rw [Category.assoc, he, ← Category.assoc]
    exact actualUniversalExpansion_kernel_fixed_off_section F s hs a ha (j ≫ r F s y) hj
  · have hb : (b F s a y).iso.hom ≫ pullback.snd (u F s) y = pullback.snd (u F s) y :=
      (b F s a y).hom_over
    rw [Category.assoc, hb]

private abbrev red {B : Type} [CommRing B] (x : B) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {x})))

include ha in
/-- A nonidentity element of the kernel produces an actual flat affine chart with a
nonzero displacement derivation. This chart meets the marked fibre and the very same
pulled arrow fixes the actual contraction over the Artinian test. -/
theorem actualUniversalExpansion_kernel_nonzero_socleDisplacement (hne : a ≠ 𝟙 _) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsArtinianRing B)
      (y : Spec (CommRingCat.of B) ⟶ S) (x : B) (hx : x ≠ 0)
      (hm : x ∈ IsLocalRing.maximalIdeal B)
      (hk : ∀ t ∈ IsLocalRing.maximalIdeal B, t * x = 0)
      (A : Type) (_ : CommRing A) (_ : Algebra B A) (_ : Module.Flat B A)
      (j : Spec (CommRingCat.of A) ⟶ (G F s y).prestable.curve) (_ : IsOpenImmersion j)
      (L : ActualSocleAffineLift x (b F s a y).iso.hom j),
        j ≫ (G F s y).prestable.projection = Spec.algebraMap B A ∧
        (b F s a y).iso.hom ≫ actualUniversalExpansionBaseChange F s hs y =
          actualUniversalExpansionBaseChange F s hs y ∧
        (cartesianStableFamilyFunctor (red x)).map (b F s a y) = 𝟙 _ ∧
        L.displacement x hx hm hk ≠ 0 ∧ ∃ z, c F s (r F s y (j z)) ∈ Set.range s := by
  obtain ⟨B, _, _, _, y, x, hx, hm, hk, _, hn, hc, hr⟩ :=
    actualUniversalExpansion_kernel_principalTest F s hs a ha hne
  obtain ⟨A, _, _, _, j, _, L, hj, hd⟩ :=
    actualStableMarked_exists_nonzero_socleDisplacement x hx hm hk (G F s y) (b F s a y) hr hn
  refine ⟨B, inferInstance, inferInstance, inferInstance, y, x, hx, hm, hk, A,
    inferInstance, inferInstance, inferInstance, j, inferInstance, L, hj, hc, hr, hd, ?_⟩
  by_contra H
  apply hd
  apply (L.displacement_zero_iff x hx hm hk).mpr
  exact actualUniversalExpansion_kernel_pulled_fixed_off_section F s hs a ha y j
    (fun z hz => H ⟨z, hz⟩)

end WP.AlgebraicGeometry.MarkedCurves
