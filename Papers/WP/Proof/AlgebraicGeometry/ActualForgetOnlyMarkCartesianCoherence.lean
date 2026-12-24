import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCartesianMorphism

/-! Composition of Cartesian arrows after contracting the component made
unstable by forgetting the sole marked point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T U : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian T]
    [IsLocallyNoetherian U] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (t : T ⟶ Spec (CommRingCat.of ℂ))
    (h : 2 < 2 * g) (F : StableMarkedCurveFamily S g 1) (G : StableMarkedCurveFamily T g 1)
    (y : T ⟶ S) (z : G.prestable.curve ⟶ F.prestable.curve)
    (P : IsPullback z G.prestable.projection F.prestable.projection y)
    (m : ∀ i, G.prestable.marks i ≫ z = y ≫ F.prestable.marks i)
    (ht : y ≫ s = t)

private abbrev C := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev Q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev Y := actualForgetOnlyMarkCanonicalAffineGlued s F h
private abbrev sectionImage := actualForgetOnlyMarkContractedSection s F h

/-- The arrow on the contracted total spaces, over the given change of base. -/
def actualForgetOnlyMarkCartesianMap
    (P : IsPullback z G.prestable.projection F.prestable.projection y)
    (m : ∀ i, G.prestable.marks i ≫ z = y ≫ F.prestable.marks i) (ht : y ≫ s = t) :
    Y t h G ⟶ Y s h F :=
  (actualForgetOnlyMarkCartesianMorphism s t h F G y z P m ht).exists.choose

theorem actualForgetOnlyMarkCartesianMap_cartesian :
    IsPullback (actualForgetOnlyMarkCartesianMap s t h F G y z P m ht)
      (Q t h G) (Q s h F) y :=
  (actualForgetOnlyMarkCartesianMorphism s t h F G y z P m ht).exists.choose_spec.1

theorem actualForgetOnlyMarkCartesianMap_point :
    sectionImage t h G ≫ actualForgetOnlyMarkCartesianMap s t h F G y z P m ht =
      y ≫ sectionImage s h F :=
  (actualForgetOnlyMarkCartesianMorphism s t h F G y z P m ht).exists.choose_spec.2.2

theorem actualForgetOnlyMarkCartesianMap_square :
    C t h G ≫ actualForgetOnlyMarkCartesianMap s t h F G y z P m ht =
      z ≫ C s h F :=
  (actualForgetOnlyMarkCartesianMorphism s t h F G y z P m ht).exists.choose_spec.2.1

theorem actualForgetOnlyMarkCartesianMap_id :
    actualForgetOnlyMarkCartesianMap s s h F F (𝟙 S) (𝟙 _)
      (IsPullback.of_horiz_isIso ⟨by simp⟩) (fun _ => by simp) (Category.id_comp s) =
        𝟙 (Y s h F) := by
  let _ : Epi (C s h F) := actualForgetOnlyMarkCanonicalAffineGluedComparison_epi s F h
  apply (cancel_epi (C s h F)).mp
  rw [actualForgetOnlyMarkCartesianMap_square, Category.comp_id, Category.id_comp]

set_option maxHeartbeats 2500000 in
-- The two routes are determined after precomposing with the very same contraction.
/-- The direct and the iterated descents agree, without any chosen identifications
of iterated pullbacks or chosen presentations of the affine charts. -/
theorem actualForgetOnlyMarkCartesianMap_comp
    (v : U ⟶ Spec (CommRingCat.of ℂ)) (H : StableMarkedCurveFamily U g 1)
    (a : U ⟶ T) (b : H.prestable.curve ⟶ G.prestable.curve)
    (R : IsPullback b H.prestable.projection G.prestable.projection a)
    (n : ∀ i, H.prestable.marks i ≫ b = a ≫ G.prestable.marks i)
    (hv : a ≫ t = v) :
    actualForgetOnlyMarkCartesianMap s v h F H (a ≫ y) (b ≫ z)
      (R.paste_horiz P) (fun i => by rw [← Category.assoc, n, Category.assoc, m, Category.assoc])
      (by rw [Category.assoc, ht, hv]) =
    actualForgetOnlyMarkCartesianMap t v h G H a b R n hv ≫
      actualForgetOnlyMarkCartesianMap s t h F G y z P m ht := by
  let _ : Epi (C v h H) := actualForgetOnlyMarkCanonicalAffineGluedComparison_epi v H h
  apply (cancel_epi (C v h H)).mp
  rw [actualForgetOnlyMarkCartesianMap_square, ← Category.assoc (C v h H),
    actualForgetOnlyMarkCartesianMap_square, Category.assoc b, Category.assoc b,
    actualForgetOnlyMarkCartesianMap_square]

end WP.AlgebraicGeometry.MarkedCurves
