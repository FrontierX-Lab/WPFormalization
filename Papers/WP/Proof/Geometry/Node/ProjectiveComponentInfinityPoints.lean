import Papers.WP.Proof.Geometry.Node.ProjectiveLineSpecialPoints
import Papers.WP.Proof.Geometry.Node.ProjectiveZeroInfinityComparison

/-! The actual P¹ infinity chart maps to the same old conic infinity chart. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveComponentSpecialPoints
open Polynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveZeroInfinity
variable (K : Type*) [Field K] (b : Bool)

def infinityProjection : ProjectiveZeroInfinity.ChartRing K b →+* ProjectiveLineInfinity.Chart K :=
  HomogeneousLocalization.map (projectionGraded K b) (by
    rintro a ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    change MvPolynomial.X 0 ^ n = componentProjection K b
      (ProjectiveNode.variableClass K (activeIndex b) ^ n)
    rw [map_pow, componentProjection_active])

theorem infinityProjection_z : infinityProjection K b (ProjectiveZeroInfinity.coordinate K b 2) =
    ProjectiveLineInfinity.coordinate K := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (componentProjection K b (ProjectiveNode.variableClass K 2))
    ⟨componentProjection K b (ProjectiveNode.variableClass K (activeIndex b) ^ 1), _⟩ = _
  simp only [map_pow, componentProjection_z, componentProjection_active]
  rfl

theorem infinityProjection_ground (c : K) :
    infinityProjection K b (algebraMap K (ProjectiveZeroInfinity.ChartRing K b) c) =
      Away.mk (lineGrading K) (ProjectiveLineInfinity.degree K) 0 (MvPolynomial.C c)
        (by exact MvPolynomial.isHomogeneous_C (Fin 2) c) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (componentProjection K b
    (algebraMap K (ProjectiveNode.CoordinateRing K) c))
      ⟨componentProjection K b (ProjectiveNode.variableClass K (activeIndex b) ^ 0), _⟩ = _
  simp only [pow_zero, map_one, AlgHom.commutes]
  rfl

theorem infinityProjection_polynomial :
    (ProjectiveLineInfinity.polynomialEquiv K).toRingHom.comp (infinityProjection K b) =
      (ProjectiveZeroInfinity.chartPolynomialEquiv K b).toRingHom := by
  let e := ProjectiveZeroInfinity.chartPolynomialEquiv K b
  let h := ((ProjectiveLineInfinity.polynomialEquiv K).toRingHom.comp
    (infinityProjection K b)).comp e.symm.toRingHom
  have hh : h = RingHom.id (Polynomial K) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change ProjectiveLineInfinity.polynomialEquiv K (infinityProjection K b (e.symm (C c))) = C c
      have hc : e.symm (C c) = algebraMap K (ProjectiveZeroInfinity.ChartRing K b) c :=
        e.symm.commutes c
      rw [hc, infinityProjection_ground, ProjectiveLineInfinity.polynomialEquiv_ground]
    · have hz : e.symm X = ProjectiveZeroInfinity.coordinate K b 2 := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        exact (ProjectiveZeroInfinity.chartToPolynomial_coordinate K b 2).symm
      change ProjectiveLineInfinity.polynomialEquiv K (infinityProjection K b (e.symm X)) = X
      rw [hz, infinityProjection_z, ProjectiveLineInfinity.polynomialEquiv_coordinate]
  apply RingHom.ext
  intro a
  have ha := RingHom.congr_fun hh (e a)
  simpa only [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv,
    AlgEquiv.symm_apply_apply, RingHom.id_apply] using ha

set_option backward.isDefEq.respectTransparency false in
theorem infinityProjection_square :
    Proj.awayι (lineGrading K) (MvPolynomial.X 0) (ProjectiveLineInfinity.degree K) Nat.zero_lt_one ≫
      componentMorphism K b = Spec.map (CommRingCat.ofHom (infinityProjection K b)) ≫
        Proj.awayι (ProjectiveNode.grading K) (ProjectiveNode.variableClass K (activeIndex b))
          (ProjectiveNode.variableClass_degree_one K (activeIndex b)) Nat.zero_lt_one := by
  have h := Proj.awayι_comp_map (projectionGraded K b) (component_relevant K b) Nat.zero_lt_one
    (ProjectiveNode.variableClass K (activeIndex b))
      (ProjectiveNode.variableClass_degree_one K (activeIndex b))
  have natural (t : LineAmbient K)
      (ht : projectionGraded K b (ProjectiveNode.variableClass K (activeIndex b)) = t) :
      Proj.awayι (lineGrading K) t
        (ht ▸ (projectionGraded K b).map_mem (ProjectiveNode.variableClass_degree_one K (activeIndex b)))
          Nat.zero_lt_one ≫ componentMorphism K b =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map (projectionGraded K b)
        (P := Submonoid.powers (ProjectiveNode.variableClass K (activeIndex b)))
        (Q := Submonoid.powers t) (by
          rintro a ⟨n, rfl⟩
          refine ⟨n, ?_⟩
          rw [map_pow, ht]))) ≫
        Proj.awayι (ProjectiveNode.grading K) (ProjectiveNode.variableClass K (activeIndex b))
          (ProjectiveNode.variableClass_degree_one K (activeIndex b)) Nat.zero_lt_one := by
    subst t
    exact h
  exact natural _ (componentProjection_active K b)

@[reassoc] theorem infinityEmbedding_component :
    ProjectiveLineInfinity.embedding K ≫ componentMorphism K b =
      ProjectiveZeroFiber.specialInfinityEmbedding K b := by
  change (Spec.map (CommRingCat.ofHom (ProjectiveLineInfinity.polynomialEquiv K).toRingHom) ≫
    Proj.awayι _ _ _ _) ≫ _ = Spec.map (CommRingCat.ofHom
      (ProjectiveZeroInfinity.chartPolynomialEquiv K b).toRingHom) ≫ Proj.awayι _ _ _ _
  rw [Category.assoc, infinityProjection_square, ← Category.assoc, ← Spec.map_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (infinityProjection_polynomial K b)

@[reassoc] theorem infinityPoint_component : ProjectiveLineSpecialPoints.infinityPoint K ≫
    componentMorphism K b =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom) ≫
        ProjectiveZeroFiber.specialInfinityEmbedding K b := by
  rw [ProjectiveLineSpecialPoints.infinityPoint, Category.assoc, infinityEmbedding_component]

end WP.Geometry.ProjectiveComponentSpecialPoints
