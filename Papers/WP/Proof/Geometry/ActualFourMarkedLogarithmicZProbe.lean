import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicProjCoordinates
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNodeIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveCoordinateProbeOverlap

/-! Dehomogenization on the actual original Z chart computes the whole
scheme map into the scalar-extended conic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial HomogeneousLocalization
open WP.AlgebraicGeometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt
open scoped TensorProduct Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing
open scoped WP.Geometry.NodeBaseChange

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private abbrev B := ProjectiveSmoothing.Base K
private abbrev S := markedBaseRing K
private abbrev A := ProjectiveSmoothing.CoordinateRing K
private abbrev T := S K ⊗[B K] A K
private abbrev G (d : ℕ) := ((ProjectiveSmoothing.grading K) d).baseChange (S K)
private abbrev f : ProjectiveSmoothing.grading K →+*ᵍ G K :=
  gradedProjScalarMap (S := S K) (ProjectiveSmoothing.grading K)
private abbrev c := ProjectiveSmoothing.variableClass K (2 : Fin 3)
private abbrev R := markedZRing K

/-- The actual base-changed Z dehomogenization uses the original map T↦xy. -/
def markedConicZDehomogeneous : T K →+* R K := by
  let φ := (zGround K).comp (algebraMap (B K) (S K))
  let ρ := (algebraMap K[X][Y] (R K)).comp (ProjectiveSmoothing.dehomogeneous K).toRingHom
  have hLeft : (zGround K).comp (algebraMap (B K) (S K)) =
      (algebraMap (R K) (R K)).comp φ := rfl
  have hRight : ρ.comp (algebraMap (B K) (A K)) = (algebraMap (R K) (R K)).comp φ := by
    apply RingHom.ext
    intro a
    change algebraMap K[X][Y] (R K) (ProjectiveSmoothing.dehomogeneous K
      (algebraMap (B K) (A K) a)) = zGround K (algebraMap (B K) (S K) a)
    simp only [(ProjectiveSmoothing.dehomogeneous K).commutes, zGround_algebraMap,
      NodeBaseChange.parameter_algebraMap]
  exact (Algebra.TensorProduct.lid (R K) (R K)).toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.mapRingHom φ (zGround K) ρ hLeft hRight)

theorem markedConicZDehomogeneous_tmul (s : S K) (a : A K) :
    markedConicZDehomogeneous K (s ⊗ₜ[B K] a) =
      zGround K s * algebraMap K[X][Y] (R K) (ProjectiveSmoothing.dehomogeneous K a) := by
  unfold markedConicZDehomogeneous
  rw [RingHom.comp_apply, Algebra.TensorProduct.mapRingHom_tmul]
  rfl

theorem markedConicZDehomogeneous_variable (i : Fin 3) :
    markedConicZDehomogeneous K (f K (ProjectiveSmoothing.variableClass K i)) =
      ![zCoordinate K 0, zCoordinate K 1, 1] i := by
  change markedConicZDehomogeneous K
    (1 ⊗ₜ[B K] ProjectiveSmoothing.variableClass K i) = _
  rw [markedConicZDehomogeneous_tmul, map_one, one_mul, ProjectiveSmoothing.dehomogeneous_variable]
  fin_cases i
  · rfl
  · rfl
  · exact map_one _

variable {D : Type} [CommRing D]

private abbrev zEval (θ : R K →+* D) : T K →+* D :=
  θ.comp (markedConicZDehomogeneous K)

theorem originalMarkedZChart_evaluation_active (θ : R K →+* D) :
    zEval K θ (f K (c K)) = 1 := by
  change θ (markedConicZDehomogeneous K (f K (c K))) = 1
  rw [markedConicZDehomogeneous_variable, show (![zCoordinate K 0, zCoordinate K 1, 1] :
    Fin 3 → R K) 2 = 1 from rfl, map_one]

private theorem originalMarkedZChart_evaluation_away_comp (θ : R K →+* D)
    (hUnit : IsUnit (zEval K θ (f K (c K)))) :
    (homogeneousCoordinateRingHom (zEval K θ) (G K) (f K (c K)) hUnit).comp
      (Away.map (f K) (c K)) =
    θ.comp ((algebraMap K[X][Y] (R K)).comp
      (ProjectiveSmoothing.chartAffineEquiv K).toRingHom) := by
  let hZ := ProjectiveSmoothing.variableClass_degree_one K (2 : Fin 3)
  ext a : 1
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ hZ a
  rw [RingHom.comp_apply, Away.map_mk]
  apply (homogeneousCoordinateRingHom_mk_iff (zEval K θ)
    (G K) _ hUnit ((f K).map_mem hZ) n _ ((f K).map_mem hp) _).mpr
  rw [originalMarkedZChart_evaluation_active, one_pow, one_mul]
  change θ (markedConicZDehomogeneous K (1 ⊗ₜ[B K] p)) =
    θ (algebraMap K[X][Y] (R K)
      (ProjectiveSmoothing.chartToAffine K (Away.mk _ hZ n p hp)))
  rw [markedConicZDehomogeneous_tmul, map_one, one_mul, ProjectiveSmoothing.chartToAffine_mk]

/-- The full original Z-chart arrow is the homogeneous probe after actual scalar change. -/
theorem originalMarkedZChart_probe (θ : R K →+* D) :
    Spec.map (CommRingCat.ofHom θ) ≫ markedZChart K ≫ (actualMarkedLogarithmicProjIso K).hom =
      homogeneousCoordinateProbe (G K) (zEval K θ) (f K (c K))
        ((f K).map_mem (ProjectiveSmoothing.variableClass_degree_one K 2)) Nat.zero_lt_one
        (by rw [originalMarkedZChart_evaluation_active]; exact isUnit_one) := by
  let π := gradedProjScalarChange (S := S K) (ProjectiveSmoothing.grading K)
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (B K) (S K)))) :=
    IsOpenImmersion.of_isLocalization (R := B K) (S := S K) (X - 1 : B K)
  let : Mono π := (gradedProjScalarChange_isPullback_allDegrees (S := S K)
    (ProjectiveSmoothing.grading K)).mono_fst_of_mono
  have hEmbed : ProjectiveZeroFiber.familyZEmbedding K =
      Spec.map (CommRingCat.ofHom (ProjectiveSmoothing.chartAffineEquiv K).toRingHom) ≫
        Proj.awayι (ProjectiveSmoothing.grading K) (c K)
          (ProjectiveSmoothing.variableClass_degree_one K 2) Nat.zero_lt_one := rfl
  apply (cancel_mono π).mp
  dsimp only [π]
  simp only [Category.assoc, actualMarkedLogarithmicProjIso_total, markedZChart_total]
  unfold homogeneousCoordinateProbe
  rw [Category.assoc]
  change _ = _ ≫ (Proj.awayι _ _ _ _ ≫ gradedProjScalarChange _)
  unfold gradedProjScalarChange
  rw [Proj.awayι_comp_map, hEmbed]
  case hs => exact ProjectiveSmoothing.variableClass_degree_one K (2 : Fin 3)
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using
    (originalMarkedZChart_evaluation_away_comp K θ _).symm

/-- The actual residue map of the true original node reads the ordered
logarithmic plane coordinates as [-1:0:-1]. -/
theorem originalMarkedZNode_logCoordinate (i : Fin 3) :
    zEval K (markedZNodeEvaluation K) (markedProjLogCoordinate K i) = ![-1, 0, -1] i := by
  let e := zEval K (markedZNodeEvaluation K)
  let T₀ := markedParameter K
  let x := f K (ProjectiveSmoothing.variableClass K 0)
  let y := f K (ProjectiveSmoothing.variableClass K 1)
  let z := f K (c K)
  have hp (j : Fin 2) : markedZNodeEvaluation K (zCoordinate K j) = 0 := by
    apply RingHom.mem_ker.mp
    rw [markedZNodeEvaluation_ker]
    fin_cases j <;> exact Ideal.subset_span (by simp)
  have hx : e x = 0 := by
    change markedZNodeEvaluation K (markedConicZDehomogeneous K
      (f K (ProjectiveSmoothing.variableClass K 0))) = 0
    rw [markedConicZDehomogeneous_variable]
    exact hp 0
  have hy : e y = 0 := by
    change markedZNodeEvaluation K (markedConicZDehomogeneous K
      (f K (ProjectiveSmoothing.variableClass K 1))) = 0
    rw [markedConicZDehomogeneous_variable]
    exact hp 1
  have hz : e z = 1 := originalMarkedZChart_evaluation_active K (markedZNodeEvaluation K)
  have hS (s : S K) : e (algebraMap (S K) (T K) s) = markedZNodeEvaluation K (zGround K s) := by
    change markedZNodeEvaluation K (markedConicZDehomogeneous K (s ⊗ₜ[B K] (1 : A K))) = _
    rw [markedConicZDehomogeneous_tmul, map_one, map_one, mul_one]
  have hT : e (algebraMap (S K) (T K) T₀) = 0 := by
    rw [hS, zGround_parameter, map_mul, hp, zero_mul]
  have hT₁ : e (algebraMap (S K) (T K) (T₀ + 1)) = 1 := by
    rw [map_add, map_one, map_add, hT, map_one, zero_add]
  fin_cases i
  · change e (x + y - (T₀ + 1) • z) = -1
    rw [Algebra.smul_def, map_sub, map_add, hx, hy, map_mul, hT₁, hz, zero_add, one_mul, zero_sub]
  · change e (x - T₀ • z) = 0
    rw [Algebra.smul_def, map_sub, hx, map_mul, hT, zero_mul, sub_zero]
  · change e (x - z) = -1
    rw [map_sub, hx, hz, zero_sub]

end WP.Geometry.GlobalConormal
