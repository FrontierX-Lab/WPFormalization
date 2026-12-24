import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalPreservesStableCurve
import Papers.WP.Proof.AlgebraicGeometry.ActualProperSheafQuotientRelativeOpen

/-! A relative isomorphism neighbourhood of the actual one-mark contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

section Detection

variable {X Y S : Scheme.{0}} (c : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ S)

private theorem cancelPoint {T V : Scheme.{0}} {f : T ⟶ S}
    (d : pullback p f ⟶ V) [Mono d] (v : V ⟶ Y) (r : V ⟶ T)
    (H : IsPullback v r q f)
    (h₁ : d ≫ v = pullback.fst p f ≫ c) (h₂ : d ≫ r = pullback.snd p f)
    (a b : T ⟶ X) (ha : a ≫ p = f) (hb : b ≫ p = f) (he : a ≫ c = b ≫ c) : a = b := by
  let u := pullback.lift a (𝟙 T) (ha.trans (Category.id_comp f).symm)
  let w := pullback.lift b (𝟙 T) (hb.trans (Category.id_comp f).symm)
  have hu : u ≫ pullback.fst p f = a := pullback.lift_fst _ _ _
  have hw : w ≫ pullback.fst p f = b := pullback.lift_fst _ _ _
  have hu' : u ≫ pullback.snd p f = 𝟙 T := pullback.lift_snd _ _ _
  have hw' : w ≫ pullback.snd p f = 𝟙 T := pullback.lift_snd _ _ _
  have e : u = w := by
    apply (cancel_mono d).mp
    apply H.hom_ext
    · rw [Category.assoc, Category.assoc, h₁, ← Category.assoc, ← Category.assoc w, hu, hw, he]
    · rw [Category.assoc, Category.assoc, h₂, hu', hw']
  exact hu.symm.trans ((congrArg (· ≫ pullback.fst p f) e).trans hw)

end Detection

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

private theorem image_over (h : 2 < 2 * g) : onImage F D h ≫ imageBase F D = q F :=
  (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F (O F D) D.frame D.covers
    (fun i => (D.opens i).property) h).2.2.2.1

private abbrev noMarks {T Y : Scheme.{0}} (_ : Y ⟶ T) : Fin 0 → (T ⟶ Y) := Fin.elim0

omit [IsNoetherianRing R] [Algebra ℂ R] in
private theorem finite_at_id {T : Scheme.{0}}
    (f : T ⟶ Spec (CommRingCat.of R))
    (h : ∀ z : T ⟶ Spec (CommRingCat.of R), z = f →
      let p := pullback.snd (q F) z
      Finite (MarkedFamilyIso p p (noMarks p) (noMarks p))) :
    let p := pullback.snd (pullback.snd (q F) f) (𝟙 T)
    Finite (MarkedFamilyIso p p (noMarks p) (noMarks p)) := by
  let E := iteratedPullbackIso (q F) f (𝟙 T)
  let p := pullback.snd (pullback.snd (q F) f) (𝟙 T)
  let r := pullback.snd (q F) (𝟙 T ≫ f)
  let M : MarkedFamilyIso p r (noMarks p) (noMarks r) :=
    ⟨E, iteratedPullbackIso_snd _ _ _, fun i => Fin.elim0 i⟩
  let _ : Finite (MarkedFamilyIso r r (noMarks r) (noMarks r)) :=
    h (𝟙 T ≫ f) (Category.id_comp f)
  exact Finite.of_injective M.automorphismEquiv M.automorphismEquiv.injective

variable (h : 2 < 2 * g) (s : ↥(Spec (CommRingCat.of R)))
    (hFin : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      f (IsLocalRing.closedPoint K) = s →
      let p := pullback.snd (q F) f
      Finite (MarkedFamilyIso p p (noMarks p) (noMarks p)))

include hFin in
set_option maxRecDepth 5600 in
set_option maxHeartbeats 8600000 in
-- Transport the comparison across frames over the actual test field.
private theorem geometric_chart (K : Type) [Field K] [IsAlgClosed K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (hy : y (IsLocalRing.closedPoint K) = s) :
    ∃ (V : Scheme.{0}) (d : pullback (q F) y ⟶ V) (v : V ⟶ (a F D).image)
        (r : V ⟶ Spec (CommRingCat.of K)), Mono d ∧ IsPullback v r (imageBase F D) y ∧
          d ≫ v = pullback.fst (q F) y ≫ onImage F D h ∧
          d ≫ r = pullback.snd (q F) y := by
  let _ : Algebra R K := (Spec.preimage y).hom.toAlgebra
  let _ : Algebra ℂ K := ((algebraMap R K).comp (algebraMap ℂ R)).toAlgebra
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℂ K).injective
  let f := Spec.algebraMap R K
  have hf : f = y := Spec.map_preimage y
  rw [← hf] at hy ⊢
  let B := cartesianStableFamily F f
  let N := actualStableCanonicalFiniteFrames_arbitraryBase B
  let d := onImage B N h
  let _ : IsIso d := actualForgetOnlyMarkCanonicalImage_isIso_of_unmarkedStable B N h
    (finite_at_id F f (fun z hz => hFin K z (by rw [hz]; exact hy)))
  let m := MarkedFamilyIso.refl B.prestable.projection B.prestable.marks
  obtain ⟨a, H, ha⟩ :=
    actualForgetOnlyMarkCanonicalImage_arbitraryBaseChangeOfMarkedIso F D B N m h
  refine ⟨_, d, a, imageBase B N, inferInstance, H, ?_, image_over B N h⟩
  exact ha.trans (congrArg (· ≫ onImage F D h) (Category.id_comp (pullback.fst (q F) f)))

include hFin in
set_option maxRecDepth 5600 in
set_option maxHeartbeats 5200000 in
-- Use single-point geometric tests on the original proper morphism to its image.
/-- Finiteness of the unmarked geometric stabilizers is needed only over the given point. -/
theorem actualForgetOnlyMarkCanonicalImage_isIso_near_unmarkedStable :
    ∃ V : (Spec (CommRingCat.of R)).Opens,
      s ∈ V ∧ IsIso (onImage F D h ∣_ (imageBase F D ⁻¹ᵁ V)) := by
  let c := onImage F D h
  obtain ⟨hc, _, _, eq, hq⟩ :=
    actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F (O F D) D.frame
      D.covers (fun i => (D.opens i).property) h
  let _ : IsProper c := hc
  let _ : UniversallyClosed (imageBase F D) := hq
  have hcq : c ≫ imageBase F D = q F := eq
  have happ := (actualForgetOnlyMarkCanonical_globalImageMap_isSheafQuotient
    F (O F D) D.frame D.covers (fun i => (D.opens i).property) h).2
  apply actualProperSheafQuotient_isIso_near_geometricPoint c (imageBase F D)
    (imageBase F D).isClosedMap happ s
  intro K _ _ a b ha he
  let t := IsLocalRing.closedPoint K
  have hy : (a ≫ q F) t = s := by
    rw [← hcq]
    exact ha
  have hb : b ≫ q F = a ≫ q F := by
    rw [← hcq, ← Category.assoc, ← Category.assoc a, he]
  obtain ⟨V, d, v, r, hd, hV, h₁, h₂⟩ := geometric_chart F D h s hFin K (a ≫ q F) hy
  exact cancelPoint c (q F) (imageBase F D) d v r hV h₁ h₂ a b rfl hb he

end Affine

end WP.AlgebraicGeometry.MarkedCurves
