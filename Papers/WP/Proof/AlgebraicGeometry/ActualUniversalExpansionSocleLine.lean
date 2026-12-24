import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionSocleOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionFieldGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualCartesianSectionComplements

/-! Nonzero infinitesimal displacement of the expansion kernel is detected on
the actual geometric exceptional projective line, off its three special points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.ProjectiveLineSpecialPoints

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

private theorem old {T : Scheme.{0}} (y : T ⟶ S)
    (x : (G F s y).prestable.curve) :
    C F s hs y x ∈ Set.range (m F s hs y) ↔ c F s (r F s y x) ∈ Set.range s := by
  have e : Set.range (m F s hs y) = (pullback.fst (p F) y) ⁻¹' Set.range s := by
    simpa only [Set.preimage_univ, Set.image_univ] using
      Scheme.image_preimage_eq_of_isPullback
        (actualContractionBaseChangedMark_isPullback (p F) s hs y) (Set.univ : Set S)
  rw [e, Set.mem_preimage, ← Scheme.Hom.comp_apply,
    show C F s hs y ≫ pullback.fst (p F) y = r F s y ≫ c F s from pullback.lift_fst _ _ _]
  rfl

private theorem newRange {T : Scheme.{0}} (y : T ⟶ S) :
    Set.range (n F s y) = (r F s y) ⁻¹' Set.range ((E F s).prestable.marks 0) :=
  actualCartesianMark_range (u F s) y (E F s).prestable.marks (E F s).prestable.section_eq 0

/-- The actual projection of the geometric fibre to the intermediate test. -/
abbrev actualExpansionGeometricProjection {T : Scheme.{0}} (y : T ⟶ S)
    {K : Type} [Field K] (v : Spec (CommRingCat.of K) ⟶ T) :=
  (iteratedPullbackIso (u F s) y v).inv ≫ pullback.fst (pullback.snd (u F s) y) v

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "k₀" => IsLocalRing.closedPoint K

set_option maxHeartbeats 1600000 in
-- The projection compares both the nested pullbacks and their actual marks.
/-- Any nonempty open of the exceptional locus avoiding the mark lifts to
a nonempty open of the exceptional line missing the attachments and the mark. -/
theorem actualUniversalExpansion_geometricExceptionalOpen {T : Scheme.{0}} (y : T ⟶ S)
    (v : Spec (CommRingCat.of K) ⟶ T) [Surjective v]
    (U : Set (G F s y).prestable.curve) (ho : IsOpen U) (hu : U.Nonempty)
    (hU : ∀ x ∈ U, C F s hs y x ∈ Set.range (m F s hs y) ∧ x ∉ Set.range (n F s y)) :
    ∃ L : ActualCanonicalExceptionalLine
        (C F s hs (v ≫ y)) (m F s hs (v ≫ y)) (n F s (v ≫ y)),
      let V := (L.j ≫ actualExpansionGeometricProjection F s y v) ⁻¹' U
      V.Nonempty ∧ IsOpen V ∧ affinePoint K 0 k₀ ∉ V ∧
        infinityPoint K k₀ ∉ V ∧ affinePoint K L.r k₀ ∉ V := by
  let e := actualExpansionGeometricProjection F s y v
  let w := v ≫ y
  have he : e ≫ r F s y = r F s w := by
    unfold e actualExpansionGeometricProjection r w
    rw [Category.assoc, ← iteratedPullbackIso_fst (u F s) y v, Iso.inv_hom_id_assoc]
  have hw (x : (G F s w).prestable.curve) (hx : e x ∈ U) :
      C F s hs w x = m F s hs w k₀ ∧ x ∉ Set.range (n F s w) := by
    obtain ⟨h₁, h₂⟩ := hU (e x) hx
    have hp : r F s y (e x) = r F s w x :=
      congrArg (fun f : pullback (u F s) w ⟶ (E F s).prestable.curve => f x) he
    rw [old F s hs y, hp, ← old F s hs w] at h₁
    rw [newRange F s y, Set.mem_preimage, hp] at h₂
    rw [newRange F s w]
    obtain ⟨t, ht⟩ := h₁
    exact ⟨ht.symm.trans (congrArg (m F s hs w) (Subsingleton.elim t k₀)), h₂⟩
  obtain ⟨x, hx⟩ := hu
  obtain ⟨z, hz⟩ := e.surjective x
  have hze : e z ∈ U := hz.symm ▸ hx
  rcases actualUniversalExpansionBaseChange_fieldGeometry F s hs w with hi | ⟨⟨L⟩, _⟩
  · obtain ⟨h₁, h₂⟩ := hw z hze
    exfalso
    apply h₂
    refine ⟨k₀, (C F s hs w).homeomorph.injective ?_⟩
    change (n F s w ≫ C F s hs w) k₀ = C F s hs w z
    rw [show n F s w ≫ C F s hs w = m F s hs w from
      actualUniversalExpansionBaseChange_mark F s hs w]
    exact h₁.symm
  refine ⟨L, ?_⟩
  have havoid (t : (G F s w).prestable.curve)
      (ht : t ∈ closure (C F s hs w ⁻¹' ({m F s hs w k₀} : Set _)ᶜ)) : e t ∉ U := by
    intro h
    obtain ⟨b, hb, hc⟩ := (mem_closure_iff.mp ht) (e ⁻¹' U) (ho.preimage e.continuous) h
    exact hc (hw b hb).1
  refine ⟨?_, ho.preimage (L.j ≫ e).continuous,
    havoid _ L.zeroAttachment, havoid _ L.infinityAttachment, ?_⟩
  · obtain ⟨b, hb⟩ : z ∈ Set.range L.j := by rw [L.range_eq]; exact (hw z hze).1
    exact ⟨b, show e (L.j b) ∈ U by rw [hb]; exact hze⟩
  · intro h
    have h' : e (n F s w k₀) ∈ U := by
      rw [← show affinePoint K L.r ≫ L.j = n F s w from L.mark]
      exact h
    exact (hw _ h').2 ⟨k₀, rfl⟩

variable {B : Type} [CommRing B] [IsLocalRing B] [IsArtinianRing B]
    (x : B) (hx : x ≠ 0) (hm : x ∈ IsLocalRing.maximalIdeal B)
    (hk : ∀ r ∈ IsLocalRing.maximalIdeal B, r * x = 0)
    {A : Type} [CommRing A] [Algebra B A] [Module.Flat B A]
    (a : E F s ⟶ E F s) (ha : a.iso.hom ≫ c F s = c F s)

include ha in
/-- Every geometric fibre of this Artinian test sees the nonzero coefficient
on an open of the exceptional line missing all three special points. -/
theorem actualUniversalExpansion_socleLine (y : Spec (CommRingCat.of B) ⟶ S)
    (v : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of B))
    {j : Spec (CommRingCat.of A) ⟶ (G F s y).prestable.curve} [IsOpenImmersion j]
    (hj : j ≫ (G F s y).prestable.projection = Spec.algebraMap B A)
    (H : ActualSocleAffineLift x ((cartesianStableFamilyFunctor y).map a).iso.hom j)
    (hne : H.displacement x hx hm hk ≠ 0) :
    ∃ (z t : A) (L : ActualCanonicalExceptionalLine
        (C F s hs (v ≫ y)) (m F s hs (v ≫ y)) (n F s (v ≫ y))),
      let V := (L.j ≫ actualExpansionGeometricProjection F s y v) ⁻¹'
        (j '' (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A)))
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal B).map (algebraMap B A)) t =
          H.displacement x hx hm hk z ∧
        V.Nonempty ∧ IsOpen V ∧ affinePoint K 0 k₀ ∉ V ∧
        infinityPoint K k₀ ∉ V ∧ affinePoint K L.r k₀ ∉ V := by
  let _ : Surjective v := ⟨fun t => ⟨k₀,
    @Subsingleton.elim (PrimeSpectrum B) (Ring.KrullDimLE.subsingleton_primeSpectrum B) _ t⟩⟩
  obtain ⟨z, t, ht, ho, hU⟩ := actualUniversalExpansion_socleOpen x hx hm hk F s hs a ha y hj H hne
  let V := PrimeSpectrum.basicOpen t
  obtain ⟨L, hL⟩ := actualUniversalExpansion_geometricExceptionalOpen F s hs y v
    (j '' (V : Set (PrimeSpectrum A))) (j.isOpenMap _ V.isOpen) (ho.image j)
    (by rintro _ ⟨P, hp, rfl⟩; exact hU P hp)
  exact ⟨z, t, L, ht, hL⟩

end WP.AlgebraicGeometry.MarkedCurves
