import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionSmoothTest

/-! Only tests at nonsmooth choices remain in the comparison of the two contractions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem cancelPulled {S T : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (ground : S ⟶ Spec (CommRingCat.of ℂ)) (G : StableMarkedCurveFamily S g 1)
    (h : 2 < 2 * g) (y : T ⟶ S) (hy : IsIso (actualForgetOnlyMarkPulledComparison ground G h y))
    (a b : T ⟶ G.prestable.curve) (ha : a ≫ G.prestable.projection = y)
    (hb : b ≫ G.prestable.projection = y)
    (he : a ≫ actualForgetOnlyMarkCanonicalAffineGluedComparison ground G h =
      b ≫ actualForgetOnlyMarkCanonicalAffineGluedComparison ground G h) : a = b := by
  let v := pullback.lift a (𝟙 T) (ha.trans (Category.id_comp y).symm)
  let w := pullback.lift b (𝟙 T) (hb.trans (Category.id_comp y).symm)
  have hv : v = w := by
    apply (cancel_mono (actualForgetOnlyMarkPulledComparison ground G h y)).mp
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, actualForgetOnlyMarkPulledComparison,
        pullback.lift_fst, ← Category.assoc, ← Category.assoc w]
      simpa only [v, w, pullback.lift_fst] using he
    · simp only [Category.assoc, actualForgetOnlyMarkPulledComparison, pullback.lift_snd, v, w]
  simpa only [v, w, pullback.lift_fst] using
    congrArg (fun k => k ≫ pullback.fst G.prestable.projection y) hv

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (ground : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 0)
    (s : S ⟶ F.prestable.curve) (hs : s ≫ F.prestable.projection = 𝟙 S) (h : 2 < 2 * g)

private abbrev expanded := actualMarkedFamilyOfUniversalSection F s
local notation "imageCurve" =>
  actualForgetOnlyMarkCanonicalAffineGlued ground (expanded F s) h
local notation "imageMap" =>
  actualForgetOnlyMarkCanonicalAffineGluedComparison ground (expanded F s) h
local notation "imageProj" =>
  actualForgetOnlyMarkCanonicalAffineGluedProjection ground (expanded F s) h
local notation "originalMap" => actualUniversalExpansionToOriginal F s


/-- On a smooth choice, both contractions distinguish all lifts over the test. -/
theorem actualUniversalExpansionComparison_smoothTest {T : Scheme.{0}} [IsLocallyNoetherian T]
    (a b : T ⟶ (expanded F s).prestable.curve)
    (hab : a ≫ (expanded F s).prestable.projection = b ≫ (expanded F s).prestable.projection)
    (hy : ∀ t, ((a ≫ (expanded F s).prestable.projection) ≫ s) t ∈ stableUnpointedSmoothOpen F) :
    a ≫ imageMap = b ≫ imageMap ↔ a ≫ originalMap = b ≫ originalMap := by
  let y := a ≫ (expanded F s).prestable.projection
  constructor
  · intro he
    have hv := actualUniversalExpansion_smoothTest_stable ground F s h y hy
    exact congrArg (fun f => f ≫ originalMap)
      (cancelPulled ground (expanded F s) h y hv a b rfl hab.symm he)
  · intro he
    exact congrArg (fun f => f ≫ imageMap)
      (actualUniversalExpansion_smoothTest_injective F s y hy a b rfl hab.symm he)

include hs in
/-- The unique comparison is equivalent to checking only geometric fibres on which
the chosen section misses the smooth locus. The base may contain nilpotents. -/
theorem actualUniversalExpansionComparison_nonsmooth_iff :
    (∃! e : imageCurve ≅ F.prestable.curve,
      imageMap ≫ e.hom = originalMap ∧ e.hom ≫ F.prestable.projection = imageProj ∧
      ((expanded F s).prestable.marks 0 ≫ imageMap) ≫ e.hom = s) ↔
      ∀ (K : Type) [Field K] [IsAlgClosed K]
        (a b : Spec (CommRingCat.of K) ⟶ (expanded F s).prestable.curve),
        a ≫ (expanded F s).prestable.projection = b ≫ (expanded F s).prestable.projection →
        (∃ t, ((a ≫ (expanded F s).prestable.projection) ≫ s) t ∉ stableUnpointedSmoothOpen F) →
        (a ≫ imageMap = b ≫ imageMap ↔ a ≫ originalMap = b ≫ originalMap) := by
  rw [actualUniversalExpansionComparison_geometric_iff ground F s hs h]
  constructor
  · exact fun H K _ _ a b hab _ => H K a b hab
  · intro H K _ _ a b hab
    by_cases hy : ∀ t, ((a ≫ (expanded F s).prestable.projection) ≫ s) t ∈
        stableUnpointedSmoothOpen F
    · exact actualUniversalExpansionComparison_smoothTest ground F s h a b hab hy
    · exact H K a b hab (not_forall.mp hy)

include hs in
/-- Forgetting the new marking after smooth expansion recovers the given family
and the original chosen point via the unique comparison of contractions. -/
theorem actualUniversalExpansionComparison_of_smooth
    (hsm : ∀ x, s x ∈ stableUnpointedSmoothOpen F) :
    ∃! e : imageCurve ≅ F.prestable.curve,
      imageMap ≫ e.hom = originalMap ∧ e.hom ≫ F.prestable.projection = imageProj ∧
      ((expanded F s).prestable.marks 0 ≫ imageMap) ≫ e.hom = s := by
  apply (actualUniversalExpansionComparison_nonsmooth_iff ground F s hs h).mpr
  rintro K _ _ a b _ ⟨t, ht⟩
  exact (ht (hsm _)).elim

end WP.AlgebraicGeometry.MarkedCurves
