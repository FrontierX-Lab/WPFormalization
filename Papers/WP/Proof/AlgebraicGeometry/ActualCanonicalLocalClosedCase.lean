import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLocalIdealDualIso
import Papers.WP.Proof.AlgebraicGeometry.ActualProperSheafQuotientRelativeOpen

/-! A changed canonical comparison over a local ring necessarily changes
on a geometric field over its closed point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F) (h : 2 < 2 * g)

private abbrev p := F.prestable.projection
private abbrev O (l : Fin D.size) : F.prestable.curve.Opens := (D.opens l).val
private abbrev u (l j : Fin D.size) : Γ(F.prestable.curve, O F D l ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame l j
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (p F)
  (fun l j => (actualOpenFrameTransition (O F D) D.frame l j).isUnit)
private abbrev q := (a F D).imageι ≫ gradedProjToCoefficients
  (actualAffineSectionRing_grade (p F) (O F D) (u F D))
private abbrev d := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun l => (D.opens l).property) h

private theorem image_over : d F D h ≫ q F D = p F :=
  (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F
    (O F D) D.frame D.covers (fun l => (D.opens l).property) h).2.2.2.1

private abbrev σ := F.prestable.marks 0

private theorem retained_over : (σ F ≫ d F D h) ≫ q F D = 𝟙 _ := by
  rw [Category.assoc, image_over]
  exact F.prestable.section_eq 0

private theorem retained_closed : IsClosedImmersion (σ F ≫ d F D h) := by
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsClosedImmersion ((σ F ≫ d F D h) ≫ q F D) := by
    rw [retained_over]
    infer_instance
  exact IsClosedImmersion.of_comp _ (q F D)


variable [IsLocalRing R]

private def restrictTop_arrowIso {X Y : Scheme.{0}} (f : X ⟶ Y) :
    Arrow.mk (f ∣_ (⊤ : Y.Opens)) ≅ Arrow.mk f := by
  let eX : (f ⁻¹ᵁ (⊤ : Y.Opens)).toScheme ≅ X := X.topIso
  exact Arrow.isoMk eX Y.topIso (morphismRestrict_ι f _).symm

omit [IsNoetherianRing R] [Algebra ℂ R] in
private theorem kills_nonunits (K : Type) [Field K] [Algebra R K]
    (hy : Spec.algebraMap R K (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint R) :
    ∀ r : R, ¬ IsUnit r → algebraMap R K r = 0 := by
  intro r hr
  have hm : r ∈ (Spec.algebraMap R K (IsLocalRing.closedPoint K)).asIdeal := by
    rw [hy]
    exact hr
  have hu : ¬ IsUnit (algebraMap R K r) := hm
  exact not_ne_iff.mp fun h => hu (isUnit_iff_ne_zero.mpr h)

set_option maxRecDepth 6100 in
set_option maxHeartbeats 6700000 in
-- Detect the geometric fibre in the original proper sheaf quotient.
/-- It suffices to treat one noninvertible geometric canonical map over
the closed point. The residue extension is not fixed in advance. -/
theorem actualForgetOnlyMarkCanonical_localClosedCase
    (hn : ¬ IsIso (d F D h)) {P : Prop}
    (H : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra ℂ K] [CharZero K] [Algebra R K],
      (∀ r : R, ¬ IsUnit r → algebraMap R K r = 0) →
      ∀ N : ActualStableCanonicalFiniteFramesArbitraryBase
          (cartesianStableFamily F (Spec.algebraMap R K)),
      ¬ IsIso (d (cartesianStableFamily F (Spec.algebraMap R K)) N h) → P) : P := by
  by_contra hp
  apply hn
  let _ : IsProper (q F D) := actualForgetOnlyMarkCanonicalAffine_proper F D h
  let _ : IsProper (d F D h) :=
    (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F
      (O F D) D.frame D.covers (fun l => (D.opens l).property) h).1
  have hc := (actualForgetOnlyMarkCanonical_globalImageMap_isSheafQuotient
    F (O F D) D.frame D.covers (fun l => (D.opens l).property) h).2
  suffices ∃ V : (Spec (CommRingCat.of R)).Opens, IsLocalRing.closedPoint R ∈ V ∧
      IsIso (d F D h ∣_ q F D ⁻¹ᵁ V) by
    obtain ⟨V,hV,he⟩ := this
    rw [IsLocalRing.closed_point_mem_iff.mp hV, Scheme.Hom.preimage_top] at he
    exact (MorphismProperty.arrow_mk_iso_iff (.isomorphisms Scheme)
      (restrictTop_arrowIso (d F D h))).mp he
  apply actualProperSheafQuotient_isIso_near_geometricPoint (d F D h) (q F D)
    (q F D).isClosedMap hc
  intro K _ _ a b ha he
  let y := a ≫ p F
  let _ : Algebra R K := (Spec.preimage y).hom.toAlgebra
  let _ : Algebra ℂ K := ((algebraMap R K).comp (algebraMap ℂ R)).toAlgebra
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℂ K).injective
  let t := Spec.algebraMap R K
  have ht : a ≫ p F = t := (Spec.map_preimage y).symm
  have ht' : b ≫ p F = t := by
    rw [← ht, ← image_over F D h, ← Category.assoc, ← Category.assoc a, he]
  have hs : t (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint R := by
    rw [← ht, ← image_over F D h]
    exact ha
  let C := cartesianStableFamily F t
  let N := actualStableCanonicalFiniteFrames_arbitraryBase C
  let c := d C N h
  let _ : IsIso c := by
    by_contra h'
    exact hp (H K (kills_nonunits K hs) N h')
  let m := MarkedFamilyIso.refl C.prestable.projection C.prestable.marks
  obtain ⟨v,hv,hm⟩ :=
    actualForgetOnlyMarkCanonicalImage_arbitraryBaseChangeOfMarkedIso F D C N m h
  have h₁ : c ≫ v = pullback.fst (p F) t ≫ d F D h :=
    hm.trans (congrArg (· ≫ d F D h) (Category.id_comp _))
  have h₂ : c ≫ q C N = pullback.snd (p F) t := image_over C N h
  let u := pullback.lift a (𝟙 _) (ht.trans (Category.id_comp t).symm)
  let w := pullback.lift b (𝟙 _) (ht'.trans (Category.id_comp t).symm)
  have e : u = w := by
    apply (cancel_mono c).mp
    apply hv.hom_ext
    · rw [Category.assoc, Category.assoc,h₁,← Category.assoc,← Category.assoc w,
        pullback.lift_fst,pullback.lift_fst,he]
    · rw [Category.assoc, Category.assoc,h₂,pullback.lift_snd,pullback.lift_snd]
  exact (show u ≫ pullback.fst (p F) t = a from pullback.lift_fst _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst (p F) t) e).trans (pullback.lift_fst _ _ _))

end WP.AlgebraicGeometry.MarkedCurves
