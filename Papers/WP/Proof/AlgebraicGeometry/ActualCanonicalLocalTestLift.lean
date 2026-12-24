import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLocalGluedComparison

/-! Every retained isomorphism of contracted families admits an actual
marked lift on each local Noetherian test of the original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s t : S ⟶ Spec (CommRingCat.of ℂ)) (F G : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev C := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev Q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev Y := actualForgetOnlyMarkCanonicalAffineGlued s F h
private abbrev M := actualForgetOnlyMarkContractedSection s F h
private abbrev p := F.prestable.projection

set_option maxRecDepth 5700 in
set_option maxHeartbeats 4600000 in
-- Compare the actual two marked points via both projections to the same base change.
/-- On every local test the lifted isomorphism respects the contractions
as maps into the original schemes. -/
theorem actualForgetOnlyMarkCanonical_localTestLift
    (v : Y s F h ≅ Y t G h) (hq : v.hom ≫ Q t G h = Q s F h)
    (hm : M s F h ≫ v.hom = M t G h)
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (y : Spec (CommRingCat.of R) ⟶ S) :
    ∃ e : cartesianStableFamily F y ⟶ cartesianStableFamily G y,
      e.iso.hom ≫ pullback.fst (p G) y ≫ C t G h =
        pullback.fst (p F) y ≫ C s F h ≫ v.hom := by
  let b := actualForgetOnlyMarkGluedBaseChange s F h y
  let d := actualForgetOnlyMarkGluedBaseChange t G h y
  let k := pullback.map (Q s F h) y (Q t G h) y v.hom (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans hq.symm) (by simp)
  let _ : IsIso k := by unfold k; infer_instance
  let w := b ≪≫ asIso k ≪≫ d.symm
  have hw : w.hom ≫ d.hom = b.hom ≫ k := by
    change (b.hom ≫ k ≫ d.inv) ≫ d.hom = _
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hfst : k ≫ pullback.fst (Q t G h) y = pullback.fst (Q s F h) y ≫ v.hom := by
    simp [k]
  have hsnd : k ≫ pullback.snd (Q t G h) y = pullback.snd (Q s F h) y := by
    simp [k]
  have hwq : w.hom ≫ Q (y ≫ t) (cartesianStableFamily G y) h =
      Q (y ≫ s) (cartesianStableFamily F y) h := by
    have hd : d.hom ≫ pullback.snd (Q t G h) y = Q (y ≫ t) (cartesianStableFamily G y) h :=
      actualForgetOnlyMarkGluedBaseChange_over t G h y
    rw [← hd, ← Category.assoc,hw,Category.assoc,hsnd]
    exact actualForgetOnlyMarkGluedBaseChange_over s F h y
  have hwm : M (y ≫ s) (cartesianStableFamily F y) h ≫ w.hom =
      M (y ≫ t) (cartesianStableFamily G y) h := by
    apply (cancel_mono d.hom).mp
    rw [Category.assoc,hw,← Category.assoc]
    unfold M b d
    rw [actualForgetOnlyMarkGluedBaseChange_section,actualForgetOnlyMarkGluedBaseChange_section]
    apply pullback.hom_ext
    · rw [Category.assoc,hfst,← Category.assoc,pullback.lift_fst,pullback.lift_fst,
        Category.assoc,show actualForgetOnlyMarkContractedSection s F h ≫ v.hom = _ from hm]
    · rw [Category.assoc,hsnd,pullback.lift_snd,pullback.lift_snd]
  obtain ⟨e,he⟩ := actualForgetOnlyMarkCanonical_localGluedComparison (y ≫ s) (y ≫ t)
    (cartesianStableFamily F y) (cartesianStableFamily G y) h w hwq hwm
  refine ⟨e,?_⟩
  have he' := congrArg (· ≫ d.hom) he
  rw [Category.assoc,Category.assoc _ w.hom,hw,← Category.assoc _ b.hom] at he'
  unfold b d at he'
  rw [actualForgetOnlyMarkGluedBaseChange_comparison,
    actualForgetOnlyMarkGluedBaseChange_comparison] at he'
  have he'' := congrArg (· ≫ pullback.fst (Q t G h) y) he'
  rw [Category.assoc,Category.assoc _ k,hfst,← Category.assoc _ (pullback.fst (Q s F h) y),
    actualForgetOnlyMarkPulledComparison,actualForgetOnlyMarkPulledComparison,
    pullback.lift_fst,pullback.lift_fst,Category.assoc] at he''
  exact he''

end WP.AlgebraicGeometry.MarkedCurves
