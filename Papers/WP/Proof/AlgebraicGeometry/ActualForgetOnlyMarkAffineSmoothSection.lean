import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkLocalSmoothSection
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkAffineCartesianRestriction

/-! Detect unmarked stability at a smooth marked image over a Noetherian affine scheme. -/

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

private abbrev empty {B C : Scheme.{0}} (_ : C ⟶ B) : Fin 0 → (B ⟶ C) := Fin.elim0

set_option maxRecDepth 6300 in
set_option maxHeartbeats 8400000 in
-- The same mark is evaluated once on the fibre of the original and once on its pullback.
/-- A geometric field test on the image suffices to check stability of the
original unmarked fibre. There is no locality assumption on the affine base. -/
theorem actualForgetOnlyMarkCanonicalAffineImage_finite_of_smoothSection
    (h : 2 < 2 * g) {K : Type} [Field K] [IsAlgClosed K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (hs : actualSectionSmoothAtFieldTest (imageBase F D)
      (F.prestable.marks 0 ≫ onImage F D h) y) :
    let r := pullback.snd (q F) y
    Finite (MarkedFamilyIso r r (empty r) (empty r)) := by
  let _ : Algebra R K := (Spec.preimage y).hom.toAlgebra
  let _ : Algebra ℂ K := ((algebraMap R K).comp (algebraMap ℂ R)).toAlgebra
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℂ K).injective
  let f := Spec.algebraMap R K
  have hf : f = y := Spec.map_preimage y
  rw [← hf] at hs ⊢
  let B := cartesianStableFamily F f
  let N := actualStableCanonicalFiniteFrames_arbitraryBase B
  let m := MarkedFamilyIso.refl B.prestable.projection B.prestable.marks
  obtain ⟨b, H, hb⟩ := actualForgetOnlyMarkCanonicalImage_arbitraryBaseChangeOfMarkedIso F D B N m h
  have hc : onImage B N h ≫ b = pullback.fst (q F) f ≫ onImage F D h :=
    hb.trans (congrArg (· ≫ onImage F D h) (Category.id_comp (pullback.fst (q F) f)))
  have ht : (B.prestable.marks 0 ≫ onImage B N h) ≫ b =
      f ≫ F.prestable.marks 0 ≫ onImage F D h := by
    have he : B.prestable.marks 0 ≫ pullback.fst (q F) f = f ≫ F.prestable.marks 0 :=
      cartesianMarks_fst (q F) f F.prestable.marks F.prestable.section_eq 0
    rw [Category.assoc, hc, ← Category.assoc, he, Category.assoc]
  let i := 𝟙 (Spec (CommRingCat.of K))
  have hv : actualSectionSmoothAtFieldTest (imageBase F D) (F.prestable.marks 0 ≫ onImage F D h)
      (i ≫ f) := by rw [show i ≫ f = f from Category.id_comp f]; exact hs
  have hu := actualSectionSmoothAtFieldTest_cartesian H ht i hv
  let r := pullback.snd (pullback.snd (q F) f) i
  let t := pullback.snd (q F) (i ≫ f)
  let E : MarkedFamilyIso r t (empty r) (empty t) :=
    ⟨iteratedPullbackIso (q F) f i, iteratedPullbackIso_snd _ _ _, fun j => Fin.elim0 j⟩
  have hr : Finite (MarkedFamilyIso r r (empty r) (empty r)) :=
    actualForgetOnlyMarkCanonicalLocalImage_finite_of_smoothSection B N h i hu
  have hfin := E.automorphismEquiv.finite_iff.mp hr
  unfold t at hfin
  rw [show i ≫ f = f from Category.id_comp f] at hfin
  exact hfin

end Affine

end WP.AlgebraicGeometry.MarkedCurves
