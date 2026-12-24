import Papers.WP.Proof.AlgebraicGeometry.ActualFlatNodeConductorRingPullback

/-! The actual branch-origin conductor on a flat node chart is also
the Cartesian scheme intersection of the normalization with the
actual original origin subscheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private local instance : Algebra (CoordinateRing K) K := (nodeResidue K).toRingHom.toAlgebra
private local instance : Algebra (CoordinateRing K) (BranchProduct K) := branchProductAlgebra K
private local instance (priority := 2000) : Module (CoordinateRing K) (BranchProduct K) :=
  Algebra.toModule

variable (T : Type) [CommRing T] [Algebra (CoordinateRing K) T]

private abbrev B := T ⊗[CoordinateRing K] BranchProduct K
private abbrev C := T ⊗[CoordinateRing K] K
private abbrev i := algebraMap T (B K T)
private abbrev o := algebraMap T (C K T)
private abbrev l := actualFlatNodeNormalization_eval K T false
private abbrev r := actualFlatNodeNormalization_eval K T true
private abbrev ρ := ((l K T).prod (r K T)).toRingHom
private abbrev diagonal := (RingHom.id (C K T)).prod (RingHom.id (C K T))

private theorem nodeResidue_surj : Function.Surjective (algebraMap (CoordinateRing K) K) := by
  intro t
  exact ⟨algebraMap K (CoordinateRing K) t, (nodeResidue K).commutes t⟩

private theorem origin_surj : Function.Surjective (o K T) :=
  TensorProduct.flip_mk_surjective (R := CoordinateRing K) T (nodeResidue_surj K)

private theorem residues_surj : Function.Surjective (ρ K T) := by
  intro x
  obtain ⟨t, ht⟩ := origin_surj K T x.1
  obtain ⟨s, hs⟩ := origin_surj K T x.2
  refine ⟨(t ⊗ₜ[CoordinateRing K] (1, 0)) + (s ⊗ₜ[CoordinateRing K] (0, 1)), ?_⟩
  apply Prod.ext
  · change l K T _ = x.1
    rw [map_add]
    change (t ⊗ₜ[CoordinateRing K] atOrigin K 1) + (s ⊗ₜ[CoordinateRing K] atOrigin K 0) = x.1
    simpa only [map_zero, map_one, TensorProduct.tmul_zero, add_zero] using
      (show (t ⊗ₜ[CoordinateRing K] (1 : K)) = x.1 from ht)
  · change r K T _ = x.2
    rw [map_add]
    change (t ⊗ₜ[CoordinateRing K] atOrigin K 0) + (s ⊗ₜ[CoordinateRing K] atOrigin K 1) = x.2
    simpa only [map_zero, map_one, TensorProduct.tmul_zero, zero_add] using
      (show (s ⊗ₜ[CoordinateRing K] (1 : K)) = x.2 from hs)

set_option maxHeartbeats 700000 in
-- The tensor comparison retains the original node scalar tower.
private theorem originalGenerator_to_chart :
    i K T (algebraMap (CoordinateRing K) T (xClass K + yClass K)) =
      ((1 : T) ⊗ₜ[CoordinateRing K] (X, X) : B K T) := by
  let a := xClass K + yClass K
  change algebraMap T (B K T) (algebraMap (CoordinateRing K) T a) = _
  rw [← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  congr 1
  change branchInclusion K (xClass K + yClass K) = _
  rw [map_add, branchInclusion_x, branchInclusion_y]
  exact Prod.ext (add_zero _) (zero_add _)

private theorem originalGenerator_origin_zero :
    o K T (algebraMap (CoordinateRing K) T (xClass K + yClass K)) = 0 := by
  let a := xClass K + yClass K
  change algebraMap T (C K T) (algebraMap (CoordinateRing K) T a) = 0
  rw [← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  change ((1 : T) ⊗ₜ[CoordinateRing K] nodeResidue K (xClass K + yClass K)) = 0
  rw [map_add, nodeResidue_xClass, nodeResidue_yClass, zero_add, TensorProduct.tmul_zero]

set_option maxHeartbeats 1800000 in
-- The normalized principal conductor is the image of the original origin relation.
/-- The exact original affine node ring maps exhibit the normalized
branch-origin ring as their actual pushout. -/
theorem actualFlatNodeConductor_isRingPushout [Module.Flat (CoordinateRing K) T] :
    IsPushout (CommRingCat.ofHom (i K T)) (CommRingCat.ofHom (o K T))
      (CommRingCat.ofHom (ρ K T)) (CommRingCat.ofHom (diagonal K T)) := by
  have hRing := actualFlatNodeConductor_isRingPullback K T
  refine IsPushout.of_isColimit' ⟨hRing.w⟩ (PushoutCocone.isColimitAux' _ (fun Q ↦ ?_))
  let u := Q.inl.hom
  let v := Q.inr.hom
  have hQ (x : T) : u (i K T x) = v (o K T x) := ConcreteCategory.congr_hom Q.condition x
  have hKer : RingHom.ker (ρ K T) ≤ RingHom.ker u := by
    rw [← actualFlatNodeNormalization_conductor_eq_branchOrigins K T,
      actualFlatNodeNormalization_conductor_eq_principal K T, Ideal.span_le,
      Set.singleton_subset_iff]
    change u ((1 : T) ⊗ₜ[CoordinateRing K] (X, X)) = 0
    rw [← originalGenerator_to_chart K T, hQ, originalGenerator_origin_zero]
    exact map_zero v
  let R := (ρ K T).liftOfSurjective (residues_surj K T) ⟨u, hKer⟩
  refine ⟨CommRingCat.ofHom R, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    exact (ρ K T).liftOfSurjective_comp (residues_surj K T) ⟨u, hKer⟩
  · apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨t, rfl⟩ := origin_surj K T x
    have h := ConcreteCategory.congr_hom hRing.w t
    change R ((diagonal K T) (o K T t)) = v (o K T t)
    change ρ K T (i K T t) = (diagonal K T) (o K T t) at h
    rw [← h]
    exact ((ρ K T).liftOfSurjective_comp_apply (residues_surj K T) ⟨u, hKer⟩ _).trans (hQ t)
  · intro m hm _
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨t, rfl⟩ := residues_surj K T x
    exact (ConcreteCategory.congr_hom hm t).trans
      ((ρ K T).liftOfSurjective_comp_apply (residues_surj K T) ⟨u, hKer⟩ t).symm

/-- The exact branch-origin fibre of an actual flat node chart is the
Cartesian scheme pullback of its original normalized projection
along its original reduced node-origin projection. -/
theorem actualFlatNodeConductor_isPullback [Module.Flat (CoordinateRing K) T] :
    IsPullback (Spec.map (CommRingCat.ofHom (ρ K T)))
      (Spec.map (CommRingCat.ofHom (diagonal K T)))
      (Spec.map (CommRingCat.ofHom (i K T))) (Spec.map (CommRingCat.ofHom (o K T))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (actualFlatNodeConductor_isRingPushout K T)

end WP.AlgebraicGeometry.MarkedCurves
