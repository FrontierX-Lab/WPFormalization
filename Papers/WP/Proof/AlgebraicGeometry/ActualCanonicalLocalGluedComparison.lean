import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLocalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedBaseChange

/-! The local marked lifting property for the actual glued canonical
contraction, without any frame or residue-field data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves


section Frames

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F) (h : 2 < 2 * g)

private abbrev p := F.prestable.projection
private abbrev O (i : Fin D.size) := (D.opens i).val
private abbrev u (i j : Fin D.size) := (actualOpenFrameTransition (O F D) D.frame i j).val
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (p F)
  (fun i j => (actualOpenFrameTransition (O F D) D.frame i j).isUnit)
private abbrev c := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h

set_option maxRecDepth 6200 in
set_option maxHeartbeats 6500000 in
-- An isomorphic affine base may have a different presentation of its coordinate ring.
private theorem affine_change {A : Type} [CommRing A] [IsNoetherianRing A] [Algebra ℂ A]
    (v : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R)) [IsIso v]
    (D' : ActualStableCanonicalFiniteFramesArbitraryBase (cartesianStableFamily F v)) :
    ∃ k : (a (cartesianStableFamily F v) D').image ⟶ (a F D).image, IsIso k ∧
      c (cartesianStableFamily F v) D' h ≫ k = pullback.fst (p F) v ≫ c F D h := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective v
  let _ : Algebra R A := f.hom.toAlgebra
  let _ : Module.Flat R A :=
    RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp
      (inferInstanceAs (Flat (Spec.map f))))
  obtain ⟨k, hk, he⟩ := actualForgetOnlyMarkCanonicalImage_flatBaseChange
    (K := A) F D D' h
  exact ⟨k, hk.isIso_fst_of_isIso (inferInstanceAs (IsIso (Spec.map f))), he⟩

set_option maxRecDepth 6200 in
set_option maxHeartbeats 6500000 in
-- Use the top affine chart and transport the two canonical image maps on that very chart.
/-- The comparison from a canonical affine frame system to the glued image
recovers the original contraction exactly. -/
theorem actualForgetOnlyMarkCanonical_affineGluedIso
    (s : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ)) :
    ∃ k : (a F D).image ⟶ actualForgetOnlyMarkCanonicalAffineGlued s F h, IsIso k ∧
      c F D h ≫ k = actualForgetOnlyMarkCanonicalAffineGluedComparison s F h := by
  let S := Spec (CommRingCat.of R)
  let i : S.affineOpens := ⟨⊤, isAffineOpen_top S⟩
  let v := stableAffineOpenBase i
  let _ : IsIso v := by
    change IsIso (isAffineOpen_top S).fromSpec
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  let _ : IsNoetherianRing Γ(S, i.val) := IsLocallyNoetherian.component_noetherian i
  let _ : Algebra ℂ Γ(S, i.val) := (openGroundConstants s i.val).hom.toAlgebra
  let G := stableFamilyAffineOpen F i
  let E := actualStableCanonicalFiniteFrames_arbitraryBase G
  let b := colimit.ι (actualForgetOnlyMarkCanonicalAffineDiagram s F h) i
  let _ : IsIso b :=
    (actualForgetOnlyMarkCanonicalAffineGlued_cartesian s F h i).isIso_fst_of_isIso
      (inferInstanceAs (IsIso v))
  obtain ⟨k, hk, he⟩ := affine_change (A := Γ(S, i.val)) F D h v E
  let r := stableFamilyAffineOpenTotal F i
  let _ : IsIso r := (IsPullback.of_hasPullback (p F) v).isIso_fst_of_isIso inferInstance
  refine ⟨inv k ≫ b, inferInstance, (cancel_epi r).mp ?_⟩
  have hm : r ≫ c F D h = c (R := Γ(S, i.val)) G E h ≫ k := he.symm
  rw [← Category.assoc, hm, Category.assoc, IsIso.hom_inv_id_assoc]
  exact (actualForgetOnlyMarkCanonicalAffineGluedComparison_chart s F h i).symm

end Frames

variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {g : ℕ}
    (s t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ))
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1) (h : 2 < 2 * g)

private abbrev q (A : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase A) :=
  (a A D).imageι ≫ gradedProjToCoefficients (actualAffineSectionRing_grade (p A) (O A D) (u A D))

private abbrev C := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
private abbrev Q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev Y := actualForgetOnlyMarkCanonicalAffineGlued s F h

set_option maxRecDepth 6200 in
set_option maxHeartbeats 6500000 in
-- Use the epimorphism of each frame comparison to avoid choices of compatible trivializations.
/-- A marked isomorphism between the glued contracted images has a lift on
the original families over any local Noetherian base. -/
theorem actualForgetOnlyMarkCanonical_localGluedComparison
    (v : Y s F h ≅ Y t G h) (hq : v.hom ≫ Q t G h = Q s F h)
    (hm : (F.prestable.marks 0 ≫ C s F h) ≫ v.hom = G.prestable.marks 0 ≫ C t G h) :
    ∃ e : F ⟶ G, e.iso.hom ≫ C t G h = C s F h ≫ v.hom := by
  let _ : Algebra ℂ R := (Spec.preimage s).hom.toAlgebra
  let D := actualStableCanonicalFiniteFrames_arbitraryBase F
  let E := actualStableCanonicalFiniteFrames_arbitraryBase G
  obtain ⟨b,hb,hf⟩ := actualForgetOnlyMarkCanonical_affineGluedIso F D h s
  obtain ⟨d,hd,hg⟩ := actualForgetOnlyMarkCanonical_affineGluedIso G E h t
  let w := asIso b ≪≫ v ≪≫ (asIso d).symm
  have hw : w.hom ≫ d = b ≫ v.hom := by
    change (b ≫ v.hom ≫ inv d) ≫ d = _
    rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  have hb' : b ≫ Q s F h = q F D := by
    let _ : Epi (c F D h) := actualForgetOnlyMarkCanonical_globalImageMap_epi F
      (O F D) D.frame D.covers (fun i => (D.opens i).property) h
    apply (cancel_epi (c F D h)).mp
    rw [← Category.assoc,hf,actualForgetOnlyMarkCanonicalAffineGluedComparison_over]
    exact (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F
      (O F D) D.frame D.covers (fun i => (D.opens i).property) h).2.2.2.1.symm
  have hd' : d ≫ Q t G h = q G E := by
    let _ : Epi (c G E h) := actualForgetOnlyMarkCanonical_globalImageMap_epi G
      (O G E) E.frame E.covers (fun i => (E.opens i).property) h
    apply (cancel_epi (c G E h)).mp
    rw [← Category.assoc,hg,actualForgetOnlyMarkCanonicalAffineGluedComparison_over]
    exact (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over G
      (O G E) E.frame E.covers (fun i => (E.opens i).property) h).2.2.2.1.symm
  have hw' : w.hom ≫ q G E = q F D := by
    rw [← hd', ← Category.assoc, hw, Category.assoc, hq, hb']
  have hs : (F.prestable.marks 0 ≫ c F D h) ≫ w.hom = G.prestable.marks 0 ≫ c G E h := by
    apply (cancel_mono d).mp
    rw [Category.assoc,hw,← Category.assoc,Category.assoc (F.prestable.marks 0),hf,
      Category.assoc (G.prestable.marks 0),hg]
    exact hm
  obtain ⟨e,he⟩ := actualForgetOnlyMarkCanonical_localComparison F D h G E w hw' hs
  refine ⟨e,?_⟩
  change e.iso.hom ≫ actualForgetOnlyMarkCanonicalAffineGluedComparison t G h =
    actualForgetOnlyMarkCanonicalAffineGluedComparison s F h ≫ v.hom
  rw [← hg, ← hf,← Category.assoc,he,Category.assoc,hw,Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves
