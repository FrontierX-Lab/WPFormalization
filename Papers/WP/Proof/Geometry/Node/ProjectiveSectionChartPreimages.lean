import Papers.WP.Proof.Geometry.Node.ProjectiveSmoothingSections

/-! Exact scheme-open preimages for the original four sections, computed
through the actual homogeneous chart maps and polynomial evaluations. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveMarkedSmoothing
open Polynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open ProjectiveNodeComponents ProjectiveSmoothingSections
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber
variable (K : Type*) [Field K]

def infinityCoordinates (b : Bool) : Fin 3 → Polynomial (Polynomial K) :=
  if b then ![C (X : Polynomial K) * X ^ 2, 1, X]
  else ![1, C (X : Polynomial K) * X ^ 2, X]

theorem familyInfinityEquiv_coordinate (b : Bool) (i : Fin 3) :
    ProjectiveZeroFiber.familyInfinityEquiv K b
      (ProjectiveZeroFiber.familyInfinityCoordinate K b i) = infinityCoordinates K b i := by
  cases b
  · exact ProjectiveSmoothing.xChartToPolynomial_coordinate K i
  · exact ProjectiveSmoothing.yChartPolynomialEquiv_coordinate K i

theorem infinityEmbedding_preimage_chart (b : Bool) (i : Fin 3) :
    ProjectiveZeroFiber.familyInfinityEmbedding K b ⁻¹ᵁ ProjectiveSmoothing.standardChart K i =
      PrimeSpectrum.basicOpen (infinityCoordinates K b i) := by
  change (Spec.map (CommRingCat.ofHom (ProjectiveZeroFiber.familyInfinityEquiv K b).toRingHom) ≫
    Proj.awayι _ _ _ _) ⁻¹ᵁ Proj.basicOpen _ _ = _
  erw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (𝒜 := ProjectiveSmoothing.grading K)
    (f_deg := ProjectiveSmoothing.variableClass_degree_one K (activeIndex b))
    (hm := Nat.zero_lt_one) (g_deg := ProjectiveSmoothing.variableClass_degree_one K i)
    Nat.zero_lt_one,
      SpecMap_preimage_basicOpen]
  congr 1
  have h : Away.isLocalizationElem
      (ProjectiveSmoothing.variableClass_degree_one K (activeIndex b))
      (ProjectiveSmoothing.variableClass_degree_one K i) =
        ProjectiveZeroFiber.familyInfinityCoordinate K b i := by
    apply HomogeneousLocalization.val_injective
    simp [Away.isLocalizationElem, ProjectiveZeroFiber.familyInfinityCoordinate, Away.val_mk]
  change ProjectiveZeroFiber.familyInfinityEquiv K b _ = _
  rw [h, familyInfinityEquiv_coordinate]

theorem infinitySection_preimage_chart (b : Bool) (i : Fin 3) :
    infinitySection K b ⁻¹ᵁ ProjectiveSmoothing.standardChart K i =
      if i = activeIndex b then ⊤ else ⊥ := by
  rw [infinitySection, Scheme.Hom.comp_preimage, infinityEmbedding_preimage_chart,
    SpecMap_preimage_basicOpen]
  fin_cases i <;> cases b <;> simp [infinityCoordinates, activeIndex]

theorem zEmbedding_preimage_chart (i : Fin 3) :
    ProjectiveZeroFiber.familyZEmbedding K ⁻¹ᵁ ProjectiveSmoothing.standardChart K i =
      PrimeSpectrum.basicOpen (![NodeAlgebra.innerX K, NodeAlgebra.outerY K, 1] i) := by
  change (Spec.map (CommRingCat.ofHom (ProjectiveSmoothing.chartAffineEquiv K).toRingHom) ≫
    Proj.awayι _ _ _ _) ⁻¹ᵁ Proj.basicOpen _ _ = _
  erw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen (𝒜 := ProjectiveSmoothing.grading K)
    (f_deg := ProjectiveSmoothing.variableClass_degree_one K 2)
    (hm := Nat.zero_lt_one) (g_deg := ProjectiveSmoothing.variableClass_degree_one K i)
    Nat.zero_lt_one,
      SpecMap_preimage_basicOpen]
  congr 1
  have h : Away.isLocalizationElem
      (ProjectiveSmoothing.variableClass_degree_one K 2)
      (ProjectiveSmoothing.variableClass_degree_one K i) =
        ProjectiveSmoothing.chartCoordinate K i := by
    apply HomogeneousLocalization.val_injective
    simp [Away.isLocalizationElem, ProjectiveSmoothing.chartCoordinate, Away.val_mk]
  change ProjectiveSmoothing.chartAffineEquiv K _ = _
  rw [h]
  fin_cases i
  · exact ProjectiveSmoothing.chartAffineEquiv_x K
  · exact ProjectiveSmoothing.chartAffineEquiv_y K
  · change ProjectiveSmoothing.chartAffineEquiv K (ProjectiveSmoothing.chartCoordinate K 2) = 1
    have hz : ProjectiveSmoothing.chartCoordinate K 2 = 1 := by
      apply HomogeneousLocalization.val_injective
      simp only [ProjectiveSmoothing.chartCoordinate, Away.val_mk, pow_one,
        HomogeneousLocalization.val_one]
      rw [Localization.mk_eq_mk']
      exact IsLocalization.mk'_self _ _
    rw [hz, map_one]

theorem movingSection_preimage_chart (b : Bool) (i : Fin 3) :
    movingSection K b ⁻¹ᵁ ProjectiveSmoothing.standardChart K i =
      PrimeSpectrum.basicOpen
        (![if b then 1 else X, if b then X else 1, (1 : Polynomial K)] i) := by
  change (Spec.map (CommRingCat.ofHom (movingPlaneMap K b).toRingHom) ≫
    ProjectiveZeroFiber.familyZEmbedding K) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage, zEmbedding_preimage_chart, SpecMap_preimage_basicOpen]
  congr 1
  fin_cases i <;> simp

theorem movingSection_preimage_smooth (b : Bool) :
    movingSection K b ⁻¹ᵁ ProjectiveSmoothing.standardChart K (killedIndex b) = ⊤ := by
  rw [movingSection_preimage_chart]
  cases b <;> simp [killedIndex]

theorem movingPlane_preimage_separator (b : Bool) :
    Spec.map (CommRingCat.ofHom (movingPlaneMap K b).toRingHom) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (NodeAlgebra.innerX K - 1) =
        PrimeSpectrum.basicOpen (if b then 0 else (X - 1 : Polynomial K)) := by
  rw [SpecMap_preimage_basicOpen]
  congr 1
  change movingPlaneMap K b (NodeAlgebra.innerX K - 1) = _
  rw [map_sub, map_one, movingPlaneMap_x]
  cases b <;> simp

end WP.Geometry.ProjectiveMarkedSmoothing
