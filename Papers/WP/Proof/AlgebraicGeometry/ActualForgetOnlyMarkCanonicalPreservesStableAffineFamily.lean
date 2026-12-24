import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalPreservesStableCurve
import Papers.WP.Proof.AlgebraicGeometry.ActualCartesianGeometricInjectivity
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkAffineCartesianRestriction

/-! No additional contraction on a family whose unmarked geometric fibres are stable. -/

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


private abbrev noMarks {T Y : Scheme.{0}} (_ : Y ⟶ T) : Fin 0 → (T ⟶ Y) := Fin.elim0

omit [IsNoetherianRing R] [Algebra ℂ R] in
private theorem finite_at_id {T : Scheme.{0}}
    (f : T ⟶ Spec (CommRingCat.of R))
    (h : ∀ z : T ⟶ Spec (CommRingCat.of R),
      let p := pullback.snd (q F) z
      Finite (MarkedFamilyIso p p (noMarks p) (noMarks p))) :
    let p := pullback.snd (pullback.snd (q F) f) (𝟙 T)
    Finite (MarkedFamilyIso p p (noMarks p) (noMarks p)) := by
  let E := iteratedPullbackIso (q F) f (𝟙 T)
  let p := pullback.snd (pullback.snd (q F) f) (𝟙 T)
  let r := pullback.snd (q F) (𝟙 T ≫ f)
  let M : MarkedFamilyIso p r (noMarks p) (noMarks r) :=
    ⟨E, iteratedPullbackIso_snd _ _ _, fun i => Fin.elim0 i⟩
  let _ : Finite (MarkedFamilyIso r r (noMarks r) (noMarks r)) := h (𝟙 T ≫ f)
  exact Finite.of_injective M.automorphismEquiv M.automorphismEquiv.injective

set_option maxRecDepth 5600 in
set_option maxHeartbeats 8600000 in
-- Detect injectivity over algebraic closures, and then descend the identity on the original scheme.
/-- This conclusion includes nonreduced bases. The inverse comes from descent
along the sheaf quotient and does not require reducedness of the total space. -/
theorem actualForgetOnlyMarkCanonicalImage_isIso_of_unmarkedStableAffine (h : 2 < 2 * g)
    (hFin : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      let p := pullback.snd (q F) f
      Finite (MarkedFamilyIso p p (noMarks p) (noMarks p))) :
    IsIso (onImage F D h) := by
  let c := onImage F D h
  have hi : Function.Injective c := by
    apply actualCartesianGeometricInjectivity c (q F) (imageBase F D) (image_over F D h)
    intro K _ _ y
    let _ : Algebra R K := (Spec.preimage y).hom.toAlgebra
    let _ : Algebra ℂ K := ((algebraMap R K).comp (algebraMap ℂ R)).toAlgebra
    let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℂ K).injective
    let f := Spec.algebraMap R K
    have hf : f = y := Spec.map_preimage y
    rw [← hf]
    let B := cartesianStableFamily F f
    let N := actualStableCanonicalFiniteFrames_arbitraryBase B
    let d := onImage B N h
    let _ : IsIso d := actualForgetOnlyMarkCanonicalImage_isIso_of_unmarkedStable B N h
      (finite_at_id F f (hFin K))
    let m := MarkedFamilyIso.refl B.prestable.projection B.prestable.marks
    obtain ⟨a, H, ha⟩ :=
      actualForgetOnlyMarkCanonicalImage_arbitraryBaseChangeOfMarkedIso F D B N m h
    refine ⟨_, d, a, imageBase B N, inferInstance, H, ?_, image_over B N h⟩
    exact ha.trans (congrArg (· ≫ c) (Category.id_comp (pullback.fst (q F) f)))
  obtain ⟨hquot, happ⟩ := actualForgetOnlyMarkCanonical_globalImageMap_isSheafQuotient
    F (O F D) D.frame D.covers (fun i => (D.opens i).property) h
  let _ : Epi c := image_epi F D h
  obtain ⟨b, hb⟩ := actualContraction_exists_morphism_desc c hquot happ (𝟙 (X F))
    (fun _ _ e => hi e)
  change IsIso c
  refine ⟨⟨b, hb, (cancel_epi c).mp ?_⟩⟩
  rw [← Category.assoc, hb, Category.id_comp, Category.comp_id]

end Affine

end WP.AlgebraicGeometry.MarkedCurves
