import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkContractedFunctor

/-! Descent of an arbitrary Cartesian arrow over locally Noetherian complex bases.
The point on the target of the contraction is allowed to be a node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian T] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (t : T ⟶ Spec (CommRingCat.of ℂ))
    (h : 2 < 2 * g) (F : StableMarkedCurveFamily S g 1) (G : StableMarkedCurveFamily T g 1)
    (y : T ⟶ S) (z : G.prestable.curve ⟶ F.prestable.curve)

private abbrev C := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev Q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev Y := actualForgetOnlyMarkCanonicalAffineGlued s F h
private abbrev B := cartesianStableFamily F y

private def marked (P : IsPullback z G.prestable.projection F.prestable.projection y)
    (m : ∀ i, G.prestable.marks i ≫ z = y ≫ F.prestable.marks i) :
    G ⟶ B F y where
  iso := P.isoPullback
  hom_over := P.isoPullback_hom_snd
  marks i := by
    change G.prestable.marks i ≫ P.isoPullback.hom =
      cartesianMarks F.prestable.projection y F.prestable.marks F.prestable.section_eq i
    apply pullback.hom_ext
    · rw [Category.assoc, P.isoPullback_hom_fst, cartesianMarks_fst, m]
    · rw [Category.assoc, P.isoPullback_hom_snd, cartesianMarks_snd, G.prestable.section_eq]

omit [IsLocallyNoetherian S] [IsLocallyNoetherian T] in
private theorem fromIso {X W : Scheme.{0}} (p : X ⟶ T) (q : W ⟶ S)
    (e : X ≅ pullback q y) (he : e.hom ≫ pullback.snd q y = p) :
    IsPullback (e.hom ≫ pullback.fst q y) p q y := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl he
  rw [Category.assoc, pullback.condition, ← Category.assoc, he]

set_option maxRecDepth 4200 in
set_option maxHeartbeats 4800000 in
-- Identify the domain with the actual pullback before comparing the two contractions.
/-- Every marked Cartesian arrow induces a unique Cartesian arrow of canonical images
commuting with the contractions and preserving the image of the marked point. -/
theorem actualForgetOnlyMarkCartesianMorphism
    (P : IsPullback z G.prestable.projection F.prestable.projection y)
    (m : ∀ i, G.prestable.marks i ≫ z = y ≫ F.prestable.marks i) (ht : y ≫ s = t) :
    ∃! u : Y t h G ⟶ Y s h F,
      IsPullback u (Q t h G) (Q s h F) y ∧
      C t h G ≫ u = z ≫ C s h F ∧
      actualForgetOnlyMarkContractedSection t G h ≫ u =
        y ≫ actualForgetOnlyMarkContractedSection s F h := by
  subst t
  let a := marked F G y z P m
  let f := (actualForgetOnlyMarkContractedFunctor (y ≫ s) h).map a
  let k := actualForgetOnlyMarkGluedBaseChange s F h y
  let e := asIso f ≪≫ k
  have ef : e.hom = f ≫ k.hom := rfl
  have hf : f ≫ Q (y ≫ s) h (B F y) = Q (y ≫ s) h G :=
    actualForgetOnlyMarkGluedArrow_over (y ≫ s) h a
  have hkq : k.hom ≫ pullback.snd (Q s h F) y = Q (y ≫ s) h (B F y) :=
    actualForgetOnlyMarkGluedBaseChange_over s F h y
  have he : e.hom ≫ pullback.snd (Q s h F) y = Q (y ≫ s) h G := by
    rw [ef, Category.assoc, hkq]
    exact hf
  let u := e.hom ≫ pullback.fst (Q s h F) y
  have ha : C (y ≫ s) h G ≫ f = P.isoPullback.hom ≫ C (y ≫ s) h (B F y) :=
    actualForgetOnlyMarkGluedArrow_square (y ≫ s) h G (B F y) a
  have hk : C (y ≫ s) h (B F y) ≫ k.hom = actualForgetOnlyMarkPulledComparison s F h y :=
    actualForgetOnlyMarkGluedBaseChange_comparison s F h y
  have hu : C (y ≫ s) h G ≫ u = z ≫ C s h F := by
    unfold u
    rw [ef, Category.assoc, ← Category.assoc (C (y ≫ s) h G), ha, Category.assoc,
      ← Category.assoc (C (y ≫ s) h (B F y)), hk, actualForgetOnlyMarkPulledComparison,
      pullback.lift_fst, ← Category.assoc, P.isoPullback_hom_fst]
  refine ⟨u, ⟨fromIso y _ _ e he, hu, ?_⟩, ?_⟩
  · change (G.prestable.marks 0 ≫ C (y ≫ s) h G) ≫ u =
      y ≫ F.prestable.marks 0 ≫ C s h F
    rw [Category.assoc, hu, ← Category.assoc, m, Category.assoc]
  · intro v hv
    let _ : Epi (C (y ≫ s) h G) :=
      actualForgetOnlyMarkCanonicalAffineGluedComparison_epi (y ≫ s) G h
    exact (cancel_epi (C (y ≫ s) h G)).mp (hv.2.1.trans hu.symm)

end WP.AlgebraicGeometry.MarkedCurves
