import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicProjCoordinates
import Papers.WP.Proof.Geometry.ActualFourMarkedOriginalDehomogenization
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveCoordinateProbeOverlap

/-! Evaluation of the actual scalar-extended Proj conic recovers the original
marked affine charts as whole scheme maps. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial HomogeneousLocalization
open WP.AlgebraicGeometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ProjectiveNodeComponents
open scoped TensorProduct WP.Geometry.ProjectiveSmoothing

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K] {D : Type} [CommRing D]

private abbrev B := ProjectiveSmoothing.Base K
private abbrev S := markedBaseRing K
private abbrev A := ProjectiveSmoothing.CoordinateRing K
private abbrev T := S K ⊗[B K] A K
private abbrev G (d : ℕ) := ((ProjectiveSmoothing.grading K) d).baseChange (S K)
private abbrev f : ProjectiveSmoothing.grading K →+*ᵍ G K :=
  gradedProjScalarMap (S := S K) (ProjectiveSmoothing.grading K)
private abbrev v (b : Bool) := ProjectiveSmoothing.variableClass K (activeIndex b)

/-- The actual affine polynomial-coordinate substitution in the original
marked homogeneous algebra over the specified coefficient map. -/
def originalMarkedPolynomialEvaluation (θ : S K →+* D) (b : Bool) (u : D) : T K →+* D :=
  (eval₂RingHom θ u).comp (markedConicPolynomialDehomogeneous K b).toRingHom

@[simp] theorem originalMarkedPolynomialEvaluation_ground
    (θ : S K →+* D) (b : Bool) (u : D) (r : S K) :
    originalMarkedPolynomialEvaluation K θ b u (r ⊗ₜ[B K] (1 : A K)) = θ r := by
  change eval₂RingHom θ u (markedConicPolynomialDehomogeneous K b (r ⊗ₜ[B K] (1 : A K))) = _
  rw [markedConicPolynomialDehomogeneous_tmul, map_one, Polynomial.map_one, mul_one]
  exact Polynomial.eval₂_C θ u

/-- The original three homogeneous variables read back in the actual
marked polynomial chart. -/
theorem originalMarkedPolynomialEvaluation_variable
    (θ : S K →+* D) (b : Bool) (u : D) (i : Fin 3) :
    originalMarkedPolynomialEvaluation K θ b u
        (1 ⊗ₜ[B K] ProjectiveSmoothing.variableClass K i) =
      if b then ![θ (markedParameter K) * u ^ 2, 1, u] i
      else ![1, θ (markedParameter K) * u ^ 2, u] i := by
  change eval₂RingHom θ u
    (markedConicPolynomialDehomogeneous K b
      (1 ⊗ₜ[B K] ProjectiveSmoothing.variableClass K i)) = _
  rw [markedConicPolynomialDehomogeneous_variable]
  cases b <;> fin_cases i <;> simp

private theorem originalMarkedPolynomialEvaluation_active (θ : S K →+* D) (b : Bool) (u : D) :
    originalMarkedPolynomialEvaluation K θ b u (f K (v K b)) = 1 := by
  change eval₂RingHom θ u (markedConicPolynomialDehomogeneous K b
    (1 ⊗ₜ[B K] ProjectiveSmoothing.variableClass K (activeIndex b))) = 1
  rw [markedConicPolynomialDehomogeneous_active, map_one]

private theorem originalMarkedPolynomialEvaluation_away_comp (θ : S K →+* D)
    (b : Bool) (u : D)
    (hUnit : IsUnit (originalMarkedPolynomialEvaluation K θ b u (f K (v K b)))) :
    (homogeneousCoordinateRingHom (originalMarkedPolynomialEvaluation K θ b u)
      (G K) (f K (v K b)) hUnit).comp (Away.map (f K) (v K b)) =
      (eval₂RingHom θ u).comp ((Polynomial.mapRingHom (algebraMap (B K) (S K))).comp
        (ProjectiveZeroFiber.familyInfinityEquiv K b).toRingHom) := by
  let hV := ProjectiveSmoothing.variableClass_degree_one K (activeIndex b)
  ext a : 1
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ hV a
  rw [RingHom.comp_apply, Away.map_mk]
  refine (homogeneousCoordinateRingHom_mk_iff (originalMarkedPolynomialEvaluation K θ b u)
    (G K) _ hUnit ((f K).map_mem hV) n _ ((f K).map_mem hp) _).mpr ?_
  rw [originalMarkedPolynomialEvaluation_active, one_pow, one_mul]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    originalPolynomialDehomogeneous_away]
  change eval₂RingHom θ u (markedConicPolynomialDehomogeneous K b (1 ⊗ₜ[B K] p)) = _
  rw [markedConicPolynomialDehomogeneous_tmul, map_one, one_mul, Polynomial.coe_mapRingHom]

/-- The true marked affine chart is the projective coordinate probe, after
the original graded scalar-change isomorphism. -/
theorem originalMarkedPolynomialChart_probe (θ : S K →+* D) (b : Bool) (u : D) :
    Spec.map (CommRingCat.ofHom (eval₂RingHom θ u)) ≫ markedPolynomialChart K b ≫
        (actualMarkedLogarithmicProjIso K).hom =
      homogeneousCoordinateProbe (G K) (originalMarkedPolynomialEvaluation K θ b u)
        (f K (v K b)) ((f K).map_mem
          (ProjectiveSmoothing.variableClass_degree_one K (activeIndex b))) Nat.zero_lt_one
        (by rw [originalMarkedPolynomialEvaluation_active]; exact isUnit_one) := by
  let π := gradedProjScalarChange (S := S K) (ProjectiveSmoothing.grading K)
  let : IsOpenImmersion (Spec.map
      (CommRingCat.ofHom (algebraMap (B K) (S K)))) :=
    IsOpenImmersion.of_isLocalization (R := B K) (S := S K) (X - 1 : B K)
  let : Mono π := (gradedProjScalarChange_isPullback_allDegrees (S := S K)
    (ProjectiveSmoothing.grading K)).mono_fst_of_mono
  apply (cancel_mono π).mp
  dsimp only [π]
  simp only [Category.assoc, actualMarkedLogarithmicProjIso_total, markedPolynomialChart_total]
  unfold homogeneousCoordinateProbe
  rw [Category.assoc]
  change _ = _ ≫ (Proj.awayι _ _ _ _ ≫ gradedProjScalarChange _)
  unfold gradedProjScalarChange
  rw [Proj.awayι_comp_map, ProjectiveZeroFiber.familyInfinityEmbedding]
  case hs => exact ProjectiveSmoothing.variableClass_degree_one K (activeIndex b)
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using
    (originalMarkedPolynomialEvaluation_away_comp K θ b u _).symm

end WP.Geometry.GlobalConormal
