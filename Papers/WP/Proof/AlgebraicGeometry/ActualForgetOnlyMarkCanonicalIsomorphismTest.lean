import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalPreservesStableFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalUnmarkedStable
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedBaseChange

/-! Test whether the original curve needs contraction after forgetting its unique mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev c := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev p := F.prestable.projection
private abbrev B := (actualForgetOnlyMarkCanonical_unmarkedStable s F h).prestable
private abbrev noMarks {V Y : Scheme.{0}} (_ : Y ⟶ V) : Fin 0 → (V ⟶ Y) := Fin.elim0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4800000 in
-- Compare automorphisms by conjugation on the actual scheme-theoretic pullback.
/-- Isomorphism of the original contraction is equivalent to finite geometric
automorphism groups after removing the marking. -/
theorem actualForgetOnlyMarkCanonicalGlued_isIso_iff :
    IsIso (c s F h) ↔ ∀ (K : Type) [Field K] [IsAlgClosed K]
      (f : Spec (CommRingCat.of K) ⟶ S), let r := pullback.snd (p F) f
      Finite (MarkedFamilyIso r r (noMarks r) (noMarks r)) := by
  refine ⟨?_, actualForgetOnlyMarkCanonicalGlued_isIso_of_unmarkedStable s F h⟩
  intro hc K _ _ f
  let M : MarkedFamilyIso (p F) (B s F h).projection (noMarks (p F)) (B s F h).marks :=
    ⟨asIso (c s F h), actualForgetOnlyMarkCanonicalAffineGluedComparison_over s F h,
      fun i => Fin.elim0 i⟩
  let e := M.cartesian f (fun i => Fin.elim0 i) (B s F h).section_eq
  let r := pullback.snd (p F) f
  let u := pullback.snd (B s F h).projection f
  let t := fibreMarks (B s F h) f
  let E : MarkedFamilyIso r u (noMarks r) t := ⟨e.iso, e.hom_over, fun i => Fin.elim0 i⟩
  let _ : Finite (MarkedFamilyIso u u t t) :=
    (actualForgetOnlyMarkCanonical_unmarkedStable s F h).stable K f
  exact Finite.of_injective E.automorphismEquiv E.automorphismEquiv.injective

/-- The same criterion on an arbitrary test evaluates the original comparison
pulled back from the base, including nonflat tests. -/
theorem actualForgetOnlyMarkPulledComparison_isIso_iff [IsLocallyNoetherian T] (y : T ⟶ S) :
    IsIso (actualForgetOnlyMarkPulledComparison s F h y) ↔
      ∀ (K : Type) [Field K] [IsAlgClosed K] (f : Spec (CommRingCat.of K) ⟶ T),
      let r := pullback.snd (pullback.snd (p F) y) f
      Finite (MarkedFamilyIso r r (noMarks r) (noMarks r)) := by
  let d := actualForgetOnlyMarkCanonicalAffineGluedComparison (y ≫ s) (cartesianStableFamily F y) h
  let E := actualForgetOnlyMarkGluedBaseChange s F h y
  have he : d ≫ E.hom = actualForgetOnlyMarkPulledComparison s F h y :=
    actualForgetOnlyMarkGluedBaseChange_comparison s F h y
  rw [← he]
  refine Iff.trans ?_ (actualForgetOnlyMarkCanonicalGlued_isIso_iff
    (y ≫ s) (cartesianStableFamily F y) h)
  change IsIso (d ≫ E.hom) ↔ IsIso d
  exact ⟨fun _ => IsIso.of_isIso_comp_right d E.hom, fun _ => inferInstance⟩

end WP.AlgebraicGeometry.MarkedCurves
