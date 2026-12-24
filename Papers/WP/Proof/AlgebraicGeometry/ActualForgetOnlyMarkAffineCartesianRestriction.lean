import Papers.WP.Proof.AlgebraicGeometry.ActualCartesianDescentByLocalTests
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalRingSquareAtPrime
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedCartesianSquareTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionMorphismDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkAffineLocalRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalImageFlatMarkedRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalImageEpi

/-! Comparison of canonical images on an arbitrary affine change of base. The two
vertical arrows to be tested are localizations. Only the upper horizontal arrow
uses the comparison over a local ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

section Affine

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] {g : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
  (D : ActualStableCanonicalFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin D.size) : (X F).Opens := (D.opens i).val
private abbrev u (i j : Fin D.size) : Γ(X F, O F D i ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame i j
private abbrev hU (i j : Fin D.size) : IsUnit (u F D i j) :=
  (actualOpenFrameTransition (O F D) D.frame i j).isUnit
private abbrev G := actualAffineSectionRing_grade (q F) (O F D) (u F D)
private abbrev b := gradedProjToCoefficients (G F D)
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (q F) (hU F D)
private abbrev imageBase := (a F D).imageι ≫ b F D
private abbrev onImage (h : 2 < 2 * g) := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h

private theorem image_epi (h : 2 < 2 * g) : Epi (onImage F D h) :=
  actualForgetOnlyMarkCanonical_globalImageMap_epi F (O F D) D.frame D.covers
    (fun i => (D.opens i).property) h

private theorem image_over (h : 2 < 2 * g) : onImage F D h ≫ imageBase F D = q F :=
  (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F (O F D) D.frame D.covers
    (fun i => (D.opens i).property) h).2.2.2.1

end Affine

private theorem pulled_closed {E V Y T S : Scheme.{0}} {v : E ⟶ V} {p : E ⟶ T}
    {u : V ⟶ S} {f : T ⟶ S} (H : IsPullback v p u f)
    (d : V ⟶ Y) (r : Y ⟶ S) (hd : IsProper d) (he : d ≫ r = u)
    (ha : (v ≫ d) ≫ r = p ≫ f) : IsClosedMap (pullback.lift (v ≫ d) p ha) := by
  let l := pullback.lift (v ≫ d) p ha
  have Hl : IsPullback v (l ≫ pullback.snd r f) (d ≫ r) f := by
    rw [he, show l ≫ pullback.snd r f = p from pullback.lift_snd _ _ _]
    exact H
  have Q : IsPullback v l d (pullback.fst r f) :=
    Hl.of_bot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback r f)
  let _ : IsProper l := MorphismProperty.of_isPullback (P := @IsProper) Q hd
  exact l.isClosedMap

section Change

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    [IsNoetherianRing R] [Algebra ℂ R] [IsNoetherianRing K] [Algebra ℂ K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F)

private abbrev y := Spec.algebraMap R K
variable (B : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g 1)
    (D' : ActualStableCanonicalFiniteFramesArbitraryBase B)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 7600000 in
-- First descend the arrow out of the sheaf quotient, then detect its comparison isomorphism.
/-- The canonical contraction commutes with an arbitrary affine Noetherian base change
and any marked identification of the original pulled family. -/
theorem actualForgetOnlyMarkCanonicalImage_arbitraryBaseChangeOfMarkedIso
    (m : MarkedFamilyIso B.prestable.projection
      (cartesianStableFamily F (y (R := R) (K := K))).prestable.projection
      B.prestable.marks (cartesianStableFamily F (y (R := R) (K := K))).prestable.marks)
    (h : 2 < 2 * g) :
    ∃ c : (a B D').image ⟶ (a F D).image,
      IsPullback c (imageBase B D') (imageBase F D) (y (R := R) (K := K)) ∧
        onImage B D' h ≫ c =
          (m.iso.hom ≫ pullback.fst (q F) (y (R := R) (K := K))) ≫ onImage F D h := by
  let f := y (R := R) (K := K)
  let x := pullback.fst (q F) f
  let v := m.iso.hom ≫ x
  have hm : m.iso.hom ≫ pullback.snd (q F) f = q B := m.hom_over
  let H : IsPullback v (q B) (q F) f :=
    (IsPullback.of_hasPullback (q F) f).of_iso' m.iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [v, x]) (hm.trans (Category.comp_id _).symm) (by simp) (by simp)
  have markings (a : Fin 1) : B.prestable.marks a ≫ v = f ≫ F.prestable.marks a := by
    rw [show v = m.iso.hom ≫ x from rfl, ← Category.assoc, m.marks]
    exact cartesianMarks_fst (q F) f F.prestable.marks F.prestable.section_eq a
  let c := onImage B D' h
  let d := onImage F D h
  let _ : Epi c := image_epi B D' h
  have ha : (v ≫ d) ≫ imageBase F D = q B ≫ f := by
    rw [Category.assoc, show d ≫ imageBase F D = q F from image_over F D h, H.w]
  have hd : IsProper d :=
    (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F (O F D) D.frame D.covers
      (fun i => (D.opens i).property) h).1
  obtain ⟨hquot, happ⟩ := actualForgetOnlyMarkCanonical_globalImageMap_isSheafQuotient
    B (O B D') D'.frame D'.covers (fun i => (D'.opens i).property) h
  refine (actualCartesianDescentByLocalTests c (q B) (imageBase B D') (v ≫ d)
    (imageBase F D) f (image_over B D' h) ha hquot.surjective
    (pulled_closed H d (imageBase F D) hd (image_over F D h) ha)
    (actualContraction_exists_morphism_desc c hquot happ (v ≫ d)) ?_).exists
  intro t
  let r := PrimeSpectrum.comap (algebraMap R K) t
  let A := Localization.AtPrime r.asIdeal
  let L := Localization.AtPrime t.asIdeal
  obtain ⟨hi, hp, ht, φ, e⟩ := actualLocalRingSquareAtPrime (R := R) (K := K) t
  let _ : Algebra A L := φ.toAlgebra
  let _ : Algebra ℂ A := ((algebraMap R A).comp (algebraMap ℂ R)).toAlgebra
  let _ : Algebra ℂ L := ((algebraMap K L).comp (algebraMap ℂ K)).toAlgebra
  let i := Spec.algebraMap K L
  let j := Spec.algebraMap R A
  let k := Spec.algebraMap A L
  have ek : k ≫ j = i ≫ f := e
  let C := cartesianStableFamily B i
  let U := cartesianStableFamily F j
  let G := actualStableCanonicalFiniteFrames_arbitraryBase C
  let N := actualStableCanonicalFiniteFrames_arbitraryBase U
  obtain ⟨w, hw⟩ := actualMarkedCartesianSquareTransport F B f i j k v H markings ek
  obtain ⟨a₁, P₁, e₁⟩ := actualForgetOnlyMarkCanonicalImage_flatBaseChange (K := L) B D' G h
  obtain ⟨a₂, P₂, e₂⟩ := actualForgetOnlyMarkCanonicalImage_flatBaseChange (K := A) F D N h
  obtain ⟨b, Q, eb⟩ :=
    actualForgetOnlyMarkCanonicalImage_localBaseChangeOfMarkedIso U N C G w h
  refine ⟨_, i, hi, hp, ht, C.prestable.curve, _, pullback.fst (q B) i, q C, a₁,
    imageBase C G, onImage C G h, b ≫ a₂, IsPullback.of_hasPullback (q B) i, P₁, ?_,
    image_epi C G h, e₁, ?_⟩
  · rw [← ek]
    exact Q.paste_horiz P₂
  · rw [← Category.assoc, eb, Category.assoc, e₂, ← Category.assoc, hw, Category.assoc]

end Change

end WP.AlgebraicGeometry.MarkedCurves
