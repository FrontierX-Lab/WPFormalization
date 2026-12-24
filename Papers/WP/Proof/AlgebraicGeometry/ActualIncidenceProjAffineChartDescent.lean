import Papers.WP.Proof.AlgebraicGeometry.ActualChangedIncidenceProjMark

/-! The literal projective incidence presentation on every affine chart of an actual expanded pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

local instance affineDescentOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v

variable {C : Scheme} (e : C ⟶ Spec (CommRingCat.of (A u v)))
  (S : Type) [CommRing S] [Algebra (A u v) S]
  (q : Spec (CommRingCat.of S) ⟶ C)
  (hq : q ≫ e = Spec.map (CommRingCat.ofHom (algebraMap (A u v) S)))

include hq in
private theorem affinePullback_isPullback :
    IsPullback (pullback.fst (expandedEtaleChart_toOriginal u v e) q ≫ pullback.fst (contraction u v) e)
      (pullback.snd (expandedEtaleChart_toOriginal u v e) q) (contraction u v)
      (Spec.map (CommRingCat.ofHom (algebraMap (A u v) S))) := by
  rw [← hq]
  exact (IsPullback.of_hasPullback (expandedEtaleChart_toOriginal u v e) q).paste_horiz
    (IsPullback.of_hasPullback (contraction u v) e)

/-- On any affine test chart, the original expanded pullback is the actual changed incidence Proj. -/
def changedIncidenceProjIsoExpandedAffineChart :
    extendedMarkedNodeIncidenceProj u v S ≅ pullback (expandedEtaleChart_toOriginal u v e) q :=
  extendedMarkedNodeIncidenceProj_expandedIso u v S ≪≫ (affinePullback_isPullback u v e S q hq).isoPullback.symm

/-- The affine chart identification respects the actual changed coefficient map. -/
theorem changedIncidenceProjIsoExpandedAffineChart_base :
    (changedIncidenceProjIsoExpandedAffineChart u v e S q hq).hom ≫
      pullback.snd (expandedEtaleChart_toOriginal u v e) q = extendedMarkedNodeIncidenceProj_toBase u v S := by
  rw [changedIncidenceProjIsoExpandedAffineChart, Iso.trans_hom, Category.assoc]
  change extendedMarkedNodeIncidenceProj_toExpanded u v S ≫
    (affinePullback_isPullback u v e S q hq).isoPullback.inv ≫ pullback.snd (expandedEtaleChart_toOriginal u v e) q = _
  rw [(affinePullback_isPullback u v e S q hq).isoPullback_inv_snd]
  exact extendedMarkedNodeIncidenceProj_toExpanded_snd u v S

/-- The same identification is compatible with the original total expanded curve. -/
theorem changedIncidenceProjIsoExpandedAffineChart_original :
    (changedIncidenceProjIsoExpandedAffineChart u v e S q hq).hom ≫
      pullback.fst (expandedEtaleChart_toOriginal u v e) q ≫ pullback.fst (contraction u v) e =
      extendedMarkedNodeIncidenceProj_toOriginal u v S ≫ (expandedIncidenceProjIso u v).inv := by
  rw [changedIncidenceProjIsoExpandedAffineChart, Iso.trans_hom, Category.assoc]
  change extendedMarkedNodeIncidenceProj_toExpanded u v S ≫
    (affinePullback_isPullback u v e S q hq).isoPullback.inv ≫
      pullback.fst (expandedEtaleChart_toOriginal u v e) q ≫ pullback.fst (contraction u v) e = _
  rw [(affinePullback_isPullback u v e S q hq).isoPullback_inv_fst]
  exact extendedMarkedNodeIncidenceProj_toExpanded_fst u v S

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
