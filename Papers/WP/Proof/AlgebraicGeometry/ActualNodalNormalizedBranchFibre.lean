import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeConductorRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericNormalizationNodeConductorChart
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleAlgebraicallyClosedPointLift
import Papers.WP.Proof.AlgebraicGeometry.ActualSplitConductorSchemeFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualCartesianRationalPointFibre

/-! Counting the two original rational branches over an actual nodal point. -/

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

private local instance : Algebra (CoordinateRing K) K := (nodeResidue K).toRingHom.toAlgebra
private local instance : Algebra (CoordinateRing K) (BranchProduct K) := branchProductAlgebra K
private local instance (priority := 2000) : Module (CoordinateRing K) (BranchProduct K) :=
  Algebra.toModule

section Chart

variable (A : Type) [CommRing A] [IsReduced A] [IsNoetherianRing A]
  (i : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion i]
  (T : Type) [CommRing T] [Algebra A T] [Algebra.Etale A T]
  [Algebra (CoordinateRing K) T] [Algebra.Etale (CoordinateRing K) T]

private abbrev chartProjection := Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ i
private abbrev chartNode := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing K) T))
private abbrev OriginRing := T ⊗[CoordinateRing K] K
private abbrev chartOriginProjection :=
  Spec.map (CommRingCat.ofHom (algebraMap T (OriginRing (K := K) T)))

set_option maxHeartbeats 1300000 in
-- Constructing the branch fibre uses two composed Cartesian squares of schemes.
/-- At a rational origin of a genuine affine node chart, the two local
branch points are exactly the rational points of the global conductor fibre. -/
def actualNormalizedConductorChartBranchFibreEquiv
    (h : chartProjection A i T ≫ q = chartNode (K := K) T ≫ nodeGround K)
    (z : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (OriginRing (K := K) T))) :
    Bool ≃ { p : Spec (CommRingCat.of K) ⟶ actualNodalNormalizedConductor q //
      p ≫ actualNodalNormalizedConductorMap q =
        z ≫ chartOriginProjection (K := K) T ≫ chartProjection A i T } := by
  let O := OriginRing (K := K) T
  let origin := chartOriginProjection (K := K) T
  let B := T ⊗[CoordinateRing K] BranchProduct K
  let pB := Spec.map (CommRingCat.ofHom (algebraMap T B))
  let diag := Spec.map (CommRingCat.ofHom (actualSplitConductorDiagonal (C := O)))
  let a := actualAffineEtaleNodeNormalizedConductorι (K := K) T
  have residueOnto : Function.Surjective (algebraMap (CoordinateRing K) K) := by
    intro r
    exact ⟨algebraMap K (CoordinateRing K) r, (nodeResidue K).commutes r⟩
  let : IsClosedImmersion origin := IsClosedImmersion.spec_of_surjective _
    (TensorProduct.flip_mk_surjective (R := CoordinateRing K) T residueOnto)
  have commutes : a ≫ pB = diag ≫ origin := (actualFlatNodeConductor_isPullback K T).w
  have e₀ : Bool ≃ { w : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (O × O)) //
      w ≫ diag = z } := by
    simpa only [CommRingCat.ofHom_hom, Spec.map_preimage] using
      actualSplitConductorSchemeFibreEquiv (Spec.preimage z).hom
  let e₁ : { w : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (O × O)) // w ≫ diag = z } ≃
      { w : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (O × O)) //
        w ≫ (a ≫ pB) = z ≫ origin } :=
    Equiv.subtypeEquivRight (fun w => by rw [commutes, ← Category.assoc, cancel_mono])
  let e₂ := actualCartesianRationalPointFibreEquiv
    (actualGenericNormalization_nodeConductorChart_isPullback q A i T h) (z ≫ origin)
  simpa only [Category.assoc] using e₀.trans (e₁.trans e₂)

end Chart

set_option maxHeartbeats 2300000 in
-- Restricting the chart to the rational origin uses the actual affine and étale pullbacks.
/-- Every original rational nodal point over the algebraically closed
ground has two genuine rational points on the normalized conductor. -/
theorem actualNormalizedConductor_rationalNodeFibre_two [IsAlgClosed K]
    (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ q = 𝟙 _)
    (node : NodeNeighbourhood q (s (IsLocalRing.closedPoint K))) :
    Nonempty (Bool ≃ {p : Spec (CommRingCat.of K) ⟶ actualNodalNormalizedConductor q //
      p ≫ actualNodalNormalizedConductorMap q = s}) := by
  let x := s (IsLocalRing.closedPoint K)
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens))
    (show x ∈ (⊤ : X.Opens) from trivial)
  let A := Γ(X, U)
  let i := hU.fromSpec
  let : IsReduced A := inferInstanceAs (IsReduced Γ(X, U))
  let : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hxi : x ∈ Set.range i := by
    change x ∈ Set.range hU.fromSpec
    rwa [hU.range_fromSpec]
  obtain ⟨c⟩ := actualAffineNodeConductorChart_exists q i node hxi
  let T := c.T
  let e := chartProjection A i T
  let n := chartNode (K := K) T
  let : Etale (Spec.map (CommRingCat.ofHom (algebraMap A T))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let : Etale e :=
    inferInstanceAs (Etale (Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ i))
  obtain ⟨y, hy, hyPoint⟩ := actualEtale_lift_algebraicallyClosedPoint e s c.point c.point_curve
  have hGround : (y ≫ n) ≫ nodeGround K = 𝟙 _ := by
    rw [Category.assoc, ← c.ground_square, ← Category.assoc, hy, hs]
  let : LocallyOfFiniteType (nodeGround K) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have hOrigin : y ≫ n = nodeOriginSection K := by
    apply ext_of_apply_closedPoint_eq (nodeGround K) hGround (nodeOriginSection_ground K)
    change n (y (IsLocalRing.closedPoint K)) = _
    rw [hyPoint, c.point_origin, nodeOriginSection_closedPoint]
  let z₀ := pullback.lift y (𝟙 _) (hOrigin.trans (Category.id_comp _).symm)
  let E := pullbackSpecIso (CoordinateRing K) T K
  let z := z₀ ≫ E.hom
  have hz : z ≫ chartOriginProjection (K := K) T = y := by
    have hp : E.inv ≫ pullback.fst n (nodeOriginSection K) = chartOriginProjection (K := K) T :=
      pullbackSpecIso_inv_fst' (CoordinateRing K) T K
    rw [← hp]
    change (z₀ ≫ E.hom) ≫ E.inv ≫ pullback.fst n (nodeOriginSection K) = y
    rw [Category.assoc, E.hom_inv_id_assoc, pullback.lift_fst]
  have hzGround : z ≫ chartOriginProjection (K := K) T ≫ e = s := by
    rw [← Category.assoc, hz, hy]
  have fibre := actualNormalizedConductorChartBranchFibreEquiv q A i T c.ground_square z
  exact ⟨by simpa only [show chartProjection A i T = e from rfl, hzGround] using fibre⟩

end WP.AlgebraicGeometry.MarkedCurves
