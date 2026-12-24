import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionKernelRigidity

/-! Intrinsic rigidity on every small extension in a base change of the expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.ProjectiveNodeComponents
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S)

private abbrev E := actualMarkedFamilyOfUniversalSection F s
private abbrev u := (E F s).prestable.projection
private abbrev p := F.prestable.projection
private abbrev c := actualUniversalExpansionToOriginal F s
private abbrev G {T : Scheme.{0}} (y : T ⟶ S) := cartesianStableFamily (E F s) y
private abbrev r {T : Scheme.{0}} (y : T ⟶ S) := pullback.fst (u F s) y
private abbrev C {T : Scheme.{0}} (y : T ⟶ S) := actualUniversalExpansionBaseChange F s hs y
private abbrev m {T : Scheme.{0}} (y : T ⟶ S) :=
  actualContractionBaseChangedMark F.prestable.projection s hs y
private abbrev n {T : Scheme.{0}} (y : T ⟶ S) := (G F s y).prestable.marks 0

variable {K : Type} [Field K] {T : Scheme.{0}} (y : T ⟶ S) (v : Spec (CommRingCat.of K) ⟶ T)

private abbrev e := actualExpansionGeometricProjection F s y v
private abbrev π := NonzeroProjectiveLine.lineStructureMorphism K
local notation "k₀" => IsLocalRing.closedPoint K

private theorem efst : e F s y v ≫ r F s y = r F s (v ≫ y) := by
  unfold e actualExpansionGeometricProjection r
  rw [Category.assoc, ← iteratedPullbackIso_fst (u F s) y v, Iso.inv_hom_id_assoc]

private theorem emark : n F s (v ≫ y) ≫ e F s y v = v ≫ n F s y := by
  let P := (E F s).prestable
  let M := iteratedCartesianMarkedIso (u F s) y v P.marks P.section_eq
  have h : n F s (v ≫ y) ≫ (iteratedPullbackIso (u F s) y v).inv =
      cartesianMarks (pullback.snd (u F s) y) v
        (G F s y).prestable.marks (G F s y).prestable.section_eq 0 := M.symm.marks 0
  rw [e, actualExpansionGeometricProjection, ← Category.assoc, h, cartesianMarks_fst]

private theorem maps_off :
    Set.MapsTo (e F s y v)
      (C F s hs (v ≫ y) ⁻¹' ({m F s hs (v ≫ y) k₀} : Set _)ᶜ)
      ((r F s y ≫ c F s) ⁻¹' (Set.range s)ᶜ) := by
  intro z hz h
  apply hz
  have h₁ : Set.range (m F s hs (v ≫ y)) = {m F s hs (v ≫ y) k₀} :=
    Set.range_eq_singleton fun t => congrArg (m F s hs (v ≫ y)) (Subsingleton.elim t k₀)
  have h₂ : Set.range (m F s hs (v ≫ y)) =
      (pullback.fst (p F) (v ≫ y)) ⁻¹' Set.range s := by
    simpa only [Set.preimage_univ, Set.image_univ] using
      Scheme.image_preimage_eq_of_isPullback
        (actualContractionBaseChangedMark_isPullback (p F) s hs (v ≫ y)) (Set.univ : Set S)
  rw [← h₁, h₂, Set.mem_preimage, ← Scheme.Hom.comp_apply,
    show C F s hs (v ≫ y) ≫ pullback.fst (p F) (v ≫ y) =
      r F s (v ≫ y) ≫ c F s from pullback.lift_fst _ _ _, ← efst F s y v, Category.assoc]
  exact h

private abbrev red {B : Type} [CommRing B] (x : B) :=
  actualSocleArrow (Ideal.Quotient.mk (Ideal.span {x}))

private theorem cancel_on_open {X Y W : Scheme.{0}} (d : X ⟶ Y)
    (V : Y.Opens) [IsIso (d ∣_ V)] (i j : W ⟶ X)
    (hij : j ≫ d = i ≫ d) (hi : ∀ z, d (i z) ∈ V) : j = i := by
  have hr : Set.range (i ≫ d) ⊆ Set.range V.ι := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨d (i z), hi z⟩, rfl⟩
  let t := IsOpenImmersion.lift V.ι (i ≫ d) hr
  have h : i ≫ d = t ≫ V.ι := (IsOpenImmersion.lift_fac _ _ _).symm
  have h' : j ≫ d = t ≫ V.ι := hij.trans h
  let H := (isPullback_morphismRestrict d V).flip
  let v := H.lift i t h
  let w := H.lift j t h'
  have hv : v ≫ (d ∣_ V) = t := H.lift_snd _ _ _
  have hw : w ≫ (d ∣_ V) = t := H.lift_snd _ _ _
  have e : w = v := (cancel_mono (d ∣_ V)).mp (hw.trans hv.symm)
  have ew : w ≫ (d ⁻¹ᵁ V).ι = j := H.lift_fst _ _ _
  rw [← ew, e]
  exact H.lift_fst _ _ _

private abbrev q := pullback.snd (p F) (p F)
private abbrev d := actualPullbackUniversalSectionContraction F s
private abbrev back := (iteratedPullbackIso (p F) (p F) s).hom ≫ pullback.fst (p F) (s ≫ p F)

/-- Any automorphism of the base-changed expansion over the actual
contraction is the identity on the part outside the chosen section. -/
theorem actualUniversalExpansion_pulled_fixed_off_section
    (a : G F s y ⟶ G F s y) (ha : a.iso.hom ≫ C F s hs y = C F s hs y)
    {W : Scheme.{0}} (i : W ⟶ (G F s y).prestable.curve)
    (hi : ∀ z, c F s (r F s y (i z)) ∉ Set.range s) : i ≫ a.iso.hom = i := by
  apply (actualUniversalExpansionBaseChange_isPullback F s hs y).hom_ext
  swap
  · rw [Category.assoc]
    exact congrArg (i ≫ ·) ha
  let _ : IsIso (s ≫ p F) := by rw [show s ≫ p F = 𝟙 S from hs]; infer_instance
  let _ : IsIso (back F s) := by unfold back; infer_instance
  have hc : c F s = d F s ≫ back F s := Category.assoc _ _ _
  have hd : ((i ≫ a.iso.hom) ≫ r F s y) ≫ d F s = (i ≫ r F s y) ≫ d F s := by
    apply (cancel_mono (back F s)).mp
    have h : r F s y ≫ c F s = C F s hs y ≫ pullback.fst (p F) y :=
      (actualUniversalExpansionBaseChange_isPullback F s hs y).w
    simp only [Category.assoc, ← hc, h]
    rw [← Category.assoc a.iso.hom, ha]
  have hm : actualPullbackUniversalOriginalSection F s ≫ back F s = s := by
    rw [← actualPullbackUniversalSectionContraction_mark, Category.assoc,
      ← show c F s = actualPullbackUniversalSectionContraction F s ≫ back F s from hc]
    exact actualUniversalExpansionToOriginal_mark F s
  let V := pullback.fst (q F) s ⁻¹ᵁ markingSupportComplement (pullback.diagonal (p F)).ker
  let _ : IsIso (d F s ∣_ V) := actualPullbackUniversalSectionContraction_off_mark_isIso F s
  apply cancel_on_open (d F s) V _ _ hd
  intro z hz
  obtain ⟨t, ht⟩ := (actualPullbackUniversalOriginalSection_mem_support_iff F s _).mp hz
  apply hi z
  refine ⟨t, ?_⟩
  have e := congrArg (fun f : S ⟶ F.prestable.curve => f t) hm
  rw [hc]
  exact e.symm.trans (congrArg (fun z => back F s z) ht)


section Artin

variable {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B]
    (x : B) (hx : x ≠ 0) (hm : x ∈ IsLocalRing.maximalIdeal B)
    (hk : ∀ t ∈ IsLocalRing.maximalIdeal B, t * x = 0)
    (y : Spec (CommRingCat.of B) ⟶ S) (vB : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of B))
    (a : G F s y ⟶ G F s y) (hc : a.iso.hom ≫ C F s hs y = C F s hs y)

set_option maxHeartbeats 3500000 in
-- Work directly in the Artinian family without assuming that its arrow descends to the base.
include hx hm hk hc vB in
/-- Rigidity for a vertical infinitesimal automorphism of any pulled expansion.
The automorphism itself need not come by pullback from the original family. -/
theorem actualUniversalExpansion_artin_small_rigid [IsAlgClosed K]
    (hr : (cartesianStableFamilyFunctor (red x)).map a = 𝟙 _) : a = 𝟙 _ := by
  by_contra hne
  obtain ⟨A, _, _, _, j, _, H, hj, hn⟩ :=
    actualStableMarked_exists_nonzero_socleDisplacement x hx hm hk (G F s y) a hr hne
  obtain ⟨z, t, ht, ho, hmark⟩ := actualStableMarked_nonzero_socleOpen x hx hm hk
    (G F s y) a hj H hn
  let _ : IsProper (p F) := F.prestable.proper
  let _ : IsClosedImmersion (s ≫ p F) := by rw [show s ≫ p F = 𝟙 S from hs]; infer_instance
  let _ : IsClosedImmersion s := IsClosedImmersion.of_comp s (p F)
  let U := (r F s y ≫ c F s) ⁻¹ᵁ
    (⟨(Set.range s)ᶜ, s.isClosedEmbedding.isClosed_range.isOpen_compl⟩ : F.prestable.curve.Opens)
  have hU {W : Scheme.{0}} (k : W ⟶ (G F s y).prestable.curve) (h : ∀ z, k z ∈ U) :
      k ≫ a.iso.hom = k :=
    actualUniversalExpansion_pulled_fixed_off_section F s hs y a hc k h
  let D := PrimeSpectrum.basicOpen t
  have hD : ∀ b ∈ j '' (D : Set (PrimeSpectrum A)),
      C F s hs y b ∈ Set.range (m F s hs y) ∧ b ∉ Set.range (n F s y) := by
    rintro _ ⟨P, hp, rfl⟩
    refine ⟨?_, hmark P hp 0⟩
    have h₁ := actualContractionBaseChangedMark_mem_support_iff (p F) s hs y (C F s hs y (j P))
    rw [Scheme.Hom.support_ker, s.isClosedEmbedding.isClosed_range.closure_eq] at h₁
    apply h₁.mp
    rw [← Scheme.Hom.comp_apply, show C F s hs y ≫ pullback.fst (p F) y = r F s y ≫ c F s
      from pullback.lift_fst _ _ _]
    by_contra h
    exact hp (H.mem_prime_of_fixed_open x hx hm hk z t ht U hU P h)
  let _ : Surjective vB := ⟨fun t => ⟨k₀,
    @Subsingleton.elim (PrimeSpectrum B) (Ring.KrullDimLE.subsingleton_primeSpectrum B) _ t⟩⟩
  obtain ⟨L, hV, oV, _⟩ := actualUniversalExpansion_geometricExceptionalOpen F s hs y vB
    _ (j.isOpenMap _ D.isOpen) (ho.image j) hD
  let i := L.j ≫ e F s y vB
  have P := actualUniversalExpansion_line_isPullback F s hs y vB L
  obtain ⟨δ, hδ⟩ := actualStableMarked_socle_pullback x hx hm hk (G F s y) a hr
    (pullback.snd (p F) y) (C F s hs y) (pullback.lift_snd _ _ _) hc i π (vB ≫ m F s hs y) P
  let V := i ⁻¹' (j '' (D : Set (PrimeSpectrum A)))
  have hEnd (w : Spec (CommRingCat.of K) ⟶ projectiveLine K)
      (hw : (w ≫ L.j) k₀ ∈ closure
        (C F s hs (vB ≫ y) ⁻¹' ({m F s hs (vB ≫ y) k₀} : Set _)ᶜ)) :
      δ.lift w = Spec.algebraMap K K[ε] ≫ w := by
    apply (actualLocalPointDisplacement_constant_iff P δ w).mpr
    have h := map_mem_closure (e F s y vB).continuous hw (maps_off F s hs y vB)
    exact (hδ w).constant_closure x hx hm hk (G F s y) a U hU h
  have hm' : δ.lift (affinePoint K L.r) = Spec.algebraMap K K[ε] ≫ affinePoint K L.r := by
    apply (actualLocalPointDisplacement_constant_iff P δ _).mpr
    apply (hδ _).constant_mark x hx hm hk (G F s y) a 0
    change (affinePoint K L.r ≫ L.j ≫ e F s y vB) k₀ ∈ Set.range (n F s y)
    rw [← Category.assoc, L.mark, emark]
    exact ⟨vB k₀, rfl⟩
  obtain ⟨R, _, _, _, w, hw, he⟩ := δ.exists_fixed_in_open L.r L.hr
    (hEnd _ L.zeroAttachment) hm' (hEnd _ L.infinityAttachment) V oV hV
  exact (hδ w).nonconstant x hx hm hk (G F s y) a hr hj H z t ht hw
    ((actualLocalPointDisplacement_constant_iff P δ w).mp he)

end Artin

end WP.AlgebraicGeometry.MarkedCurves
