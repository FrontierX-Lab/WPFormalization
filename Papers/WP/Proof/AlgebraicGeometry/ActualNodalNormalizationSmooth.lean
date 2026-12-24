import Papers.WP.Proof.AlgebraicGeometry.ActualGenericNormalizationNodeConductorChart
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericNormalizationSmoothLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothAtEtaleDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenNodalFibre

/-! The genuine normalization of an original nodal curve is smooth of
relative dimension one. This uses the actual smooth and normalized node
charts and the original normalization projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]

private abbrev N := (actualGenericStalkCoproductMap X).normalization
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization

set_option maxHeartbeats 1800000 in
-- Use the actual open normalization isomorphism near the original smooth point.
omit [LocallyOfFiniteType q] in
private theorem originalNormalization_smoothAt_over_smooth [LocallyOfFiniteType (f ≫ q)]
    (y : N (X := X)) (h : SmoothAt q (f y)) : SmoothAt (f ≫ q) y := by
  obtain ⟨A, _, i, hi, z, hz, hIso⟩ := actualGenericStalkNormalization_smoothAffine_isIso q h
  let _ : IsOpenImmersion i := hi
  let g := pullback.fst f i
  let p := pullback.snd f i
  let _ : IsIso p := hIso
  let _ : Etale g := inferInstanceAs (Etale (pullback.fst f i))
  obtain ⟨w, hw, hp⟩ :=
    Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f i) y z hz.symm
  have hGround : p ≫ i ≫ q = g ≫ f ≫ q := by
    rw [← Category.assoc p, ← pullback.condition, Category.assoc]
  have hGround' : (asIso p).inv ≫ g ≫ f ≫ q = i ≫ q := by
    rw [← hGround]
    change (asIso p).inv ≫ (asIso p).hom ≫ i ≫ q = i ≫ q
    rw [Iso.inv_hom_id_assoc]
  have hzSmooth : SmoothAt (i ≫ q) z := smoothAt_openImmersion q i (hz.symm ▸ h)
  have hLift := smoothAt_transport (asIso p).symm (g ≫ f ≫ q) hGround' hzSmooth
  have hp' : (asIso p).inv z = w := by
    rw [← hp]
    change (asIso p).inv (p w) = w
    change ((asIso p).hom ≫ (asIso p).inv) w = w
    rw [Iso.hom_inv_id]
    rfl
  exact hw ▸ actualSmoothAt_of_etaleLift (f ≫ q) g w (hp' ▸ hLift)

private local instance : Algebra (CoordinateRing K) (BranchProduct K) := branchProductAlgebra K

set_option maxHeartbeats 2600000 in
-- The actual normalized branch chart is both Cartesian over the original curve and étale over the branch pair.
omit [LocallyOfFiniteType q] in
private theorem originalNormalization_smoothAt_over_node [LocallyOfFiniteType (f ≫ q)]
    (y : N (X := X)) (c₀ : NodeNeighbourhood q (f y)) : SmoothAt (f ≫ q) y := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens))
    (show f y ∈ (⊤ : X.Opens) from trivial)
  let A := Γ(X, U)
  let i := hU.fromSpec
  let _ : _root_.IsReduced A := inferInstanceAs (_root_.IsReduced Γ(X, U))
  let _ : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hx' : f y ∈ Set.range i := by change f y ∈ Set.range hU.fromSpec; rwa [hU.range_fromSpec]
  obtain ⟨c⟩ := actualAffineNodeConductorChart_exists q i c₀ hx'
  let T := c.T
  let R := CoordinateRing K
  let P := BranchProduct K
  let B := T ⊗[R] P
  let j := Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ i
  let k := Spec.map (CommRingCat.ofHom (algebraMap R T))
  let z := Spec.map (CommRingCat.ofHom (algebraMap T B))
  let w := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
    P →ₐ[R] B).toRingHom)
  let _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap A T))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let _ : Etale j := inferInstanceAs (Etale (Spec.map _ ≫ i))
  let _ : Etale k :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let H₀ := actualGenericStalkNormalization_affineEtaleIsPullback A i T
  let E := actualAffineEtaleNode_absNormalizationIso K T
  let a := E.inv ≫ H₀.isoPullback.hom ≫ pullback.fst f j
  have hE : E.inv ≫ (actualAffineTotalQuotientMap T).fromNormalization = z := by
    rw [← actualAffineEtaleNode_absNormalizationIso_over K T, Iso.inv_hom_id_assoc]
  have H : IsPullback a z f j := by
    apply H₀.of_iso' E.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · rw [Iso.refl_hom, Category.comp_id]
      exact congrArg (E.inv ≫ ·) H₀.isoPullback_hom_fst.symm
    · simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using hE
    · simp
    · rfl
  let _ : Etale a := MorphismProperty.of_isPullback (P := @Etale) H.flip inferInstance
  have HB : IsPullback w z (branchMorphism K) k :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R T P)).flip
  let _ : Etale w := MorphismProperty.of_isPullback (P := @Etale) HB.flip inferInstance
  let p := Spec.map (CommRingCat.ofHom (algebraMap K P))
  let _ : SmoothOfRelativeDimension 1 p := branchGround_smooth K
  have hGround : a ≫ f ≫ q = w ≫ p := calc
    _ = (a ≫ f) ≫ q := (Category.assoc _ _ _).symm
    _ = z ≫ j ≫ q := by rw [H.w, Category.assoc]
    _ = z ≫ k ≫ nodeGround K := congrArg (z ≫ ·) c.ground_square
    _ = (z ≫ k) ≫ nodeGround K := (Category.assoc _ _ _).symm
    _ = w ≫ p := by rw [← HB.w, Category.assoc, branch_ground]
  let _ : SmoothOfRelativeDimension 1 (a ≫ f ≫ q) :=
    hGround.symm ▸ inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (w ≫ p))
  obtain ⟨r, hr, _⟩ := Scheme.exists_preimage_of_isPullback H y c.point c.point_curve.symm
  exact hr ▸ actualSmoothAt_of_etaleLift (f ≫ q) a r (smoothAt_of_smooth (a ≫ f ≫ q) r)

variable [CharZero K]

set_option maxHeartbeats 1900000 in
-- Descend the smoothness of the actual chart at every point of the original normalization.
/-- The complete actual normalization of a reduced original nodal
field curve is smooth of relative dimension one over its original field. -/
theorem actualGenericStalkNormalization_smoothOfRelativeDimension
    (hNodal : AtWorstNodal q) {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) :
    SmoothOfRelativeDimension 1 (f (X := X) ≫ q) := by
  let _ : IsFinite (f (X := X)) := actualGenericStalkNormalization_isFinite q e
  have hLift (y : N (X := X)) : SmoothAt (f ≫ q) y := by
    rcases hNodal (f y) with hs | hn
    · exact originalNormalization_smoothAt_over_smooth q y hs
    · obtain ⟨c⟩ := hn
      exact originalNormalization_smoothAt_over_node q y c
  choose T i hi y hy hs using hLift
  let U : (N (X := X)).OpenCover := Scheme.Cover.mkOfCovers _ T i
    (fun x ↦ ⟨x, y x, hy x⟩) hi
  exact IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension 1) U hs

/-- Every actual normalized component is a smooth original field curve
with the literal normalization and closed component maps. -/
theorem actualReducedCurveComponentNormalization_smoothOfRelativeDimension
    (hNodal : AtWorstNodal q) {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1)) :
    SmoothOfRelativeDimension 1
      (actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
        actualReducedCurveComponentι (e j) ≫ q) := by
  let C := fun k ↦ actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))
  let E := actualGenericStalkNormalization_componentsIso e q
  let i := Sigma.ι C j ≫ E.inv
  let _ : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (Sigma.ι C j ≫ E.inv))
  have hf : E.hom ≫ actualReducedCurveComponentNormalizationMap e = f :=
    actualGenericStalkNormalization_componentsIso_over e q
  have h := actualGenericStalkNormalization_smoothOfRelativeDimension q hNodal e
  let _ : SmoothOfRelativeDimension 1 (f (X := X) ≫ q) := h
  have hs : SmoothOfRelativeDimension 1 (i ≫ f ≫ q) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (i ≫ f ≫ q))
  have hi : Sigma.ι C j ≫ actualReducedCurveComponentNormalizationMap e =
      actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
        actualReducedCurveComponentι (e j) := Sigma.ι_comp_desc _ _
  simp only [i, ← hf, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc (Sigma.ι C j), hi] at hs
  exact hs

end WP.AlgebraicGeometry.MarkedCurves
