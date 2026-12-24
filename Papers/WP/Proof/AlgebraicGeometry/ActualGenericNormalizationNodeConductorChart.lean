import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkNormalizationAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineEtaleAbsoluteNodeNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatNodeConductorCartesian
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularEtaleOrigin

/-! On a genuine original affine étale node chart, the actual
normalization conductor fibre consists of both original branch
origin copies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]

/-- The actual inverse image of the reduced original singular locus
in the original global normalization. -/
abbrev actualNodalNormalizedConductor :=
  pullback (actualGenericStalkCoproductMap X).fromNormalization (actualNodalSingularι q)

/-- The literal original morphism from the normalized conductor to the
original curve. -/
abbrev actualNodalNormalizedConductorMap : actualNodalNormalizedConductor q ⟶ X :=
  pullback.fst _ _ ≫ (actualGenericStalkCoproductMap X).fromNormalization

private local instance : Algebra (CoordinateRing K) K := (nodeResidue K).toRingHom.toAlgebra
private local instance : Algebra (CoordinateRing K) (BranchProduct K) := branchProductAlgebra K
private local instance (priority := 2000) : Module (CoordinateRing K) (BranchProduct K) :=
  Algebra.toModule

private abbrev scalar (A T : Type) [CommRing A] [CommRing T] [Algebra A T] :=
  Spec.map (CommRingCat.ofHom (algebraMap A T))

variable (A : Type) [CommRing A] [IsReduced A] [IsNoetherianRing A]
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
  (T : Type) [CommRing T] [Algebra A T] [Algebra.Etale A T]
  [Algebra (CoordinateRing K) T] [Algebra.Etale (CoordinateRing K) T]

private abbrev eCurve := scalar A T ≫ i
private abbrev eNode := scalar (CoordinateRing K) T
private abbrev B := T ⊗[CoordinateRing K] BranchProduct K
private abbrev C := T ⊗[CoordinateRing K] K
private abbrev pB := scalar T (B (K := K) T)
private abbrev pC := scalar T (C (K := K) T)
private abbrev originρ := ((actualFlatNodeNormalization_eval K T false).prod
  (actualFlatNodeNormalization_eval K T true)).toRingHom
private abbrev originΔ := (RingHom.id (C (K := K) T)).prod (RingHom.id (C (K := K) T))
private abbrev a' := Spec.map (CommRingCat.ofHom (originρ (K := K) T))
private abbrev b' := Spec.map (CommRingCat.ofHom (originΔ (K := K) T))

/-- The genuine closed pair of branch origins in the actual
affine normalized node chart. -/
abbrev actualAffineEtaleNodeNormalizedConductorι :
    Spec (CommRingCat.of (C (K := K) T × C (K := K) T)) ⟶
      Spec (CommRingCat.of (B (K := K) T)) :=
  a' (K := K) T

private instance curveChart_etale : Etale (eCurve A i T) := by
  let _ : Etale (scalar A T) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  exact inferInstanceAs (Etale (scalar A T ≫ i))

private instance nodeChart_etale : Etale (eNode (K := K) T) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

private abbrev N := (actualGenericStalkCoproductMap X).normalization
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev g := actualNodalSingularι q

private abbrev normalizedChartProjection :
    (actualAffineTotalQuotientMap T).normalization ⟶ N (X := X) :=
  (actualGenericStalkNormalization_affineEtaleIsPullback A i T).isoPullback.hom ≫
    pullback.fst (f (X := X)) (eCurve A i T)

private abbrev toNormChart : Spec (CommRingCat.of (B (K := K) T)) ⟶ N (X := X) :=
  (actualAffineEtaleNode_absNormalizationIso K T).inv ≫ normalizedChartProjection A i T

private theorem toNormChart_isPullback :
    IsPullback (toNormChart A i T) (pB (K := K) T) (f (X := X)) (eCurve A i T) := by
  let E := actualAffineEtaleNode_absNormalizationIso K T
  let H := actualGenericStalkNormalization_affineEtaleIsPullback A i T
  have hE : E.inv ≫ (actualAffineTotalQuotientMap T).fromNormalization = pB (K := K) T := by
    rw [← actualAffineEtaleNode_absNormalizationIso_over K T, Iso.inv_hom_id_assoc]
  apply H.of_iso' E.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (E.inv ≫ ·) H.isoPullback_hom_fst.symm
  · simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using hE
  · simp
  · simp

/-- The original affine étale normalization maps to the actual global normalization. -/
abbrev actualGenericNormalization_nodeChartToGlobal :
    Spec (CommRingCat.of (B (K := K) T)) ⟶ N (X := X) :=
  toNormChart A i T

/-- The actual normalization of the genuine affine node chart is Cartesian
over the original global normalization. -/
theorem actualGenericNormalization_nodeChart_isPullback :
    IsPullback (actualGenericNormalization_nodeChartToGlobal (K := K) A i T)
      (pB (K := K) T) (f (X := X)) (eCurve A i T) :=
  toNormChart_isPullback A i T

variable (h : eCurve A i T ≫ q = eNode (K := K) T ≫ nodeGround K)

private abbrev originChartIso : Spec (CommRingCat.of (C (K := K) T)) ≅
    pullback (eCurve A i T) (g q) :=
  (pullbackSpecIso (CoordinateRing K) T K).symm ≪≫
    (actualNodalSingular_etaleNodeOriginIso q (eCurve A i T) (eNode (K := K) T) h).symm

private abbrev toOriginChart : Spec (CommRingCat.of (C (K := K) T)) ⟶ actualNodalSingularScheme q :=
  (originChartIso q A i T h).hom ≫ pullback.snd (eCurve A i T) (g q)

omit [AlgebraicGeometry.IsReduced X] [_root_.IsReduced A] [IsNoetherianRing A] in
private theorem originChartIso_over :
    (originChartIso q A i T h).hom ≫ pullback.fst (eCurve A i T) (g q) = pC (K := K) T := by
  let E := actualNodalSingular_etaleNodeOriginIso q (eCurve A i T) (eNode (K := K) T) h
  have hE : E.inv ≫ pullback.fst (eCurve A i T) (g q) =
      pullback.fst (eNode (K := K) T) (nodeOriginSection K) := by
    rw [← actualNodalSingular_etaleNodeOriginIso_over q (eCurve A i T) (eNode (K := K) T) h,
      Iso.inv_hom_id_assoc]
  change (pullbackSpecIso (CoordinateRing K) T K).inv ≫ E.inv ≫ _ = _
  rw [hE]
  exact pullbackSpecIso_inv_fst' (CoordinateRing K) T K

omit [AlgebraicGeometry.IsReduced X] [_root_.IsReduced A] [IsNoetherianRing A] in
private theorem toOriginChart_isPullback :
    IsPullback (toOriginChart q A i T h) (pC (K := K) T) (g q) (eCurve A i T) := by
  let E := originChartIso q A i T h
  have hk := originChartIso_over q A i T h
  refine (IsPullback.of_iso_pullback ⟨?_⟩ E hk rfl).flip
  rw [Category.assoc, ← pullback.condition]
  exact (congrArg (· ≫ eCurve A i T) hk).symm.trans (Category.assoc _ _ _)

private theorem toConductorChart_comm :
    (a' (K := K) T ≫ toNormChart A i T) ≫ f (X := X) =
      (b' (K := K) T ≫ toOriginChart q A i T h) ≫ g q := by
  let HN := toNormChart_isPullback (K := K) A i T
  let HD := toOriginChart_isPullback q A i T h
  let HC := actualFlatNodeConductor_isPullback K T
  calc
    _ = a' (K := K) T ≫ pB (K := K) T ≫ eCurve A i T :=
      (Category.assoc _ _ _).trans (congrArg (a' (K := K) T ≫ ·) HN.w)
    _ = (a' (K := K) T ≫ pB (K := K) T) ≫ eCurve A i T := (Category.assoc _ _ _).symm
    _ = (b' (K := K) T ≫ pC (K := K) T) ≫ eCurve A i T :=
      congrArg (· ≫ eCurve A i T) HC.w
    _ = b' (K := K) T ≫ pC (K := K) T ≫ eCurve A i T := Category.assoc _ _ _
    _ = _ := (congrArg (b' (K := K) T ≫ ·) HD.w.symm).trans (Category.assoc _ _ _).symm

/-- Both actual normalized branch origins on the genuine chart map to
the actual normalized conductor of the original curve. -/
abbrev actualGenericNormalization_nodeConductorChartToGlobal :
    Spec (CommRingCat.of (C (K := K) T × C (K := K) T)) ⟶ actualNodalNormalizedConductor q :=
  pullback.lift (a' (K := K) T ≫ toNormChart A i T) (b' (K := K) T ≫ toOriginChart q A i T h)
    (toConductorChart_comm q A i T h)

set_option maxHeartbeats 1800000 in
-- Cancel the actual bottom conductor square from the genuine original node diagram.
/-- The original normalized conductor pulls back on the exact
normalized affine étale node to the genuine two branch origins. -/
theorem actualGenericNormalization_nodeConductorChart_topIsPullback :
    IsPullback (a' (K := K) T) (actualGenericNormalization_nodeConductorChartToGlobal q A i T h)
      (actualGenericNormalization_nodeChartToGlobal (K := K) A i T)
      (pullback.fst (f (X := X)) (g q)) := by
  let W := actualGenericNormalization_nodeConductorChartToGlobal q A i T h
  let HN := toNormChart_isPullback (K := K) A i T
  let HD := toOriginChart_isPullback q A i T h
  let HC := actualFlatNodeConductor_isPullback K T
  let HG := IsPullback.of_hasPullback (f (X := X)) (g q)
  have hFst : W ≫ pullback.fst _ _ = a' (K := K) T ≫ toNormChart A i T :=
    pullback.lift_fst _ _ _
  have hSnd : W ≫ pullback.snd _ _ = b' (K := K) T ≫ toOriginChart q A i T h :=
    pullback.lift_snd _ _ _
  have HOuter : IsPullback (a' (K := K) T) (W ≫ pullback.snd _ _)
      (toNormChart A i T ≫ f (X := X)) (g q) := by
    rw [hSnd, HN.w]
    exact HC.paste_vert HD.flip
  exact (IsPullback.paste_vert_iff HG hFst.symm).mp HOuter

set_option maxHeartbeats 2200000 in
-- Paste the genuine branch, origin, and full normalization squares along their exact projections.
/-- The actual normalized conductor on the original common affine
étale node chart is the genuine Cartesian pullback of the original
normalized conductor, with one origin copy for each actual branch. -/
theorem actualGenericNormalization_nodeConductorChart_isPullback :
    IsPullback (actualGenericNormalization_nodeConductorChartToGlobal q A i T h)
      (a' (K := K) T ≫ pB (K := K) T) (actualNodalNormalizedConductorMap q) (eCurve A i T) := by
  exact (actualGenericNormalization_nodeConductorChart_topIsPullback q A i T h).flip.paste_vert
    (toNormChart_isPullback (K := K) A i T)

end WP.AlgebraicGeometry.MarkedCurves
