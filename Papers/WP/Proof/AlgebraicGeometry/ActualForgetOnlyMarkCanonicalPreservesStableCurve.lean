import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricCanonicalInvariants
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilityOfFiniteAutomorphisms
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualGeneratedSectionProjComparison

/-! The canonical morphism itself on a curve already stable without its marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

section Transport

variable {X Y : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
    (u : ∀ i j, Γ(X, O i ⊓ O j)) (f : Y ⟶ X) [IsIso f]

private theorem irrelevant :
    HomogeneousIdeal.irrelevant (actualZariskiLineSectionRing_grade
      (fun i => f ⁻¹ᵁ O i) (actualZariskiGluedLine_restrictTransition O u f)) ≤
      (HomogeneousIdeal.irrelevant (actualZariskiLineSectionRing_grade O u)).map
        (actualZariskiLineSectionRing_gradedPullback O u f) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd y hy
  let E := actualZariskiLineSectionRing_pullbackIso O u f
  let x := E.symm y
  have hey : E x = y := E.apply_symm_apply y
  have hx : x ∈ actualZariskiLineSectionRing_grade O u d :=
    (actualZariskiLineSectionRing_pullbackIso_mem_grade O u f d x).mp
      (by change E x ∈ _; rw [hey]; exact hy)
  have hm := Ideal.mem_map_of_mem
    (actualZariskiLineSectionRing_gradedPullback O u f).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hd hx)
  change E x ∈ _ at hm
  rwa [hey] at hm

private theorem iso_on_source (hu : ∀ i j, IsUnit (u i j))
    (hO : actualZariskiLineSectionProj_hasPositiveCover O u)
    (h : IsIso (actualZariskiLineSectionProj_comparison (fun i => f ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u f)
      (fun i j => (hu i j).map (f.app (O i ⊓ O j)).hom)
      (actualZariskiLineSectionProj_hasPositiveCover_pullback O u f hO))) :
    IsIso (actualZariskiLineSectionProj_comparison O u hu hO) := by
  let E := actualZariskiLineSectionRing_pullbackIso O u f
  let J := projectiveIsoOfDegreeAgreement E
    (actualZariskiLineSectionRing_pullbackIso_mem_grade O u f)
  let B := actualZariskiLineSectionProj_comparison O u hu hO
  let C := actualZariskiLineSectionProj_comparison (fun i => f ⁻¹ᵁ O i)
    (actualZariskiGluedLine_restrictTransition O u f)
    (fun i j => (hu i j).map (f.app (O i ⊓ O j)).hom)
    (actualZariskiLineSectionProj_hasPositiveCover_pullback O u f hO)
  have hc : C ≫ J.inv = f ≫ B :=
    actualZariskiLineSectionProj_comparison_pullback O u f (irrelevant O u f) hu hO
  have : IsIso C := h
  have k : IsIso (inv f ≫ C ≫ J.inv) := inferInstance
  rw [hc, IsIso.inv_hom_id_assoc] at k
  exact k

end Transport

variable {K : Type} [Field K] [Algebra ℂ K]
    {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin D.size) : (X F).Opens := (D.opens i).val
private abbrev u (i j : Fin D.size) : Γ(X F, O F D i ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame i j
private abbrev hU (i j : Fin D.size) : IsUnit (u F D i j) :=
  (actualOpenFrameTransition (O F D) D.frame i j).isUnit
private abbrev W := actualZariskiLineSectionProj_generatedOpen (O F D) (u F D)
private abbrev G := actualAffineSectionRing_grade (q F) (O F D) (u F D)
private abbrev b := gradedProjToCoefficients (G F D)
private abbrev I := actualAffineSectionRing_groundProjIso (q F) (O F D) (u F D)
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (q F) (hU F D)
private abbrev imageBase := (a F D).imageι ≫ b F D
private abbrev whole (h : 2 < 2 * g) := actualForgetOnlyMarkCanonical_globalComparison F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h
private abbrev onImage (h : 2 < 2 * g) := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h

private theorem w_top (h : 2 < 2 * g) : W F D = ⊤ :=
  actualForgetOnlyMarkCanonical_generatedOpen_eq_top F (O F D) D.frame D.covers
    (fun i => (D.opens i).property) h

private theorem positive (h : 2 < 2 * g) :
    actualZariskiLineSectionProj_hasPositiveCover (O F D) (u F D) :=
  (actualZariskiLineSectionProj_positiveCover_iff_generatedOpen_eq_top (O F D) (u F D)).mpr
    (w_top F D h)

private abbrev raw (h : 2 < 2 * g) :=
  actualZariskiLineSectionProj_comparison (O F D) (u F D) (hU F D) (positive F D h)

private theorem whole_eq_raw (h : 2 < 2 * g) : whole F D h ≫ (I F D).hom = raw F D h := by
  let _ : IsIso (W F D).ι := by rw [w_top F D h, ← Scheme.topIso_hom]; infer_instance
  change (inv (W F D).ι ≫ actualZariskiLineSectionProj_generatedMap
    (O F D) (u F D) (hU F D) ≫ (I F D).inv) ≫ (I F D).hom = raw F D h
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    actualZariskiLineSectionProj_generatedMap_eq_ι_comp_comparison (O F D) (u F D) (hU F D)
      (positive F D h), IsIso.inv_hom_id_assoc]

private theorem image_comp (h : 2 < 2 * g) : onImage F D h ≫ (a F D).imageι = whole F D h :=
  (actualForgetOnlyMarkCanonical_globalImageMap_properSurjective_over F (O F D) D.frame D.covers
    (fun i => (D.opens i).property) h).2.2.1


private abbrev y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) := 𝟙 _
private abbrev t := pullback.fst (q F) y
private abbrev r := pullback.snd (q F) y
private abbrev s₀ : Fin 0 → (Spec (CommRingCat.of K) ⟶ pullback (q F) y) := Fin.elim0

variable [IsAlgClosed K] [CharZero K]

set_option maxRecDepth 5200 in
set_option maxHeartbeats 6200000 in
-- The degree test takes place on the original normalization over the geometric point.
private theorem raw_iso (h : 2 < 2 * g)
    (hFin : Finite (MarkedFamilyIso (r F) (r F) (s₀ F) (s₀ F))) : IsIso (raw F D h) := by
  let E := F.prestable.geometricFibres K y
  let _ : IsProper (r F) := E.proper
  let _ : IsReduced (pullback (q F) y) :=
    actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : AlgebraicGeometry.IsNoetherian (pullback (q F) y) :=
    actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : ConnectedSpace ↥(pullback (q F) y) :=
    actualPointedPrestableGeometricFibre_connectedSpace F.prestable y
  obtain ⟨_, ⟨e⟩⟩ := exists_actualPointedPrestableGeometricFibre_componentEnumeration F.prestable y
  have hn := actualNodalMarkedNumericalStability_of_finiteMarkedAutomorphisms (r F) e
    (s₀ F) (fun i => Fin.elim0 i) E.nodal E.dimension.le (g := g) h E.genus hFin
  have hc := actualForgetOnlyMarkFibre_hasAffinePositiveCover_of_positiveDegree
    F y (O F D) D.frame e D.covers (fun i => (D.opens i).property) (by
      intro j
      let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
      let w := actualReducedCurveComponentι (e j)
      change 2 < 2 * Module.finrank K (nativeStructureCohomology ((v ≫ w) ≫ r F) 1) + _
      rw [Category.assoc]
      exact hn j)
  let _ : IsIso (t F) := (IsPullback.of_hasPullback (q F) y).isIso_fst_of_isIso (by
    unfold y
    infer_instance)
  let V := fun i => t F ⁻¹ᵁ O F D i
  let _ : (pullback (q F) y).IsSeparated := by
    constructor
    rw [← terminal.comp_from (r F)]
    infer_instance
  have hv (i : Fin D.size) : IsAffineOpen (V i) := (D.opens i).property.preimage (t F)
  have ha (i : Fin D.size) : IsAffineOpen (⊤ ⊓ V i) := by
    rw [top_inf_eq]
    exact hv i
  have hb (i j : Fin D.size) : IsAffineOpen (⊤ ⊓ (V i ⊓ V j)) := by
    simpa only [top_inf_eq] using (hv i).inf (hv j)
  apply iso_on_source (O F D) (u F D) (t F) (hU F D) (positive F D h)
  refine actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover _ _ ha hb _ (r F) ?_
  intro x
  obtain ⟨d, hd, s, hx, hs⟩ := hc x
  exact ⟨d, hd, s, hs, hx⟩

/-- Over an algebraically closed field, finite unmarked automorphisms imply
that the actual map to the canonical image is an isomorphism. -/
theorem actualForgetOnlyMarkCanonicalImage_isIso_of_unmarkedStable (h : 2 < 2 * g)
    (hFin : Finite (MarkedFamilyIso (r F) (r F) (s₀ F) (s₀ F))) : IsIso (onImage F D h) := by
  let d := (a F D).imageι ≫ (I F D).hom
  have hd : onImage F D h ≫ d = raw F D h := by
    unfold d
    rw [← Category.assoc, image_comp, whole_eq_raw]
  have hr := raw_iso F D h hFin
  have hw : IsIso (onImage F D h ≫ d) := hd.symm ▸ hr
  let z := d ≫ inv (onImage F D h ≫ d)
  have hz : onImage F D h ≫ z = 𝟙 _ := by
    unfold z
    rw [← Category.assoc, IsIso.hom_inv_id]
  have hm : Mono d := by unfold d; infer_instance
  refine ⟨⟨z, hz, (cancel_mono d).mp ?_⟩⟩
  unfold z
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

end WP.AlgebraicGeometry.MarkedCurves
