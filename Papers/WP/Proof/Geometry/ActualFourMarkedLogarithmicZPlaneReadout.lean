import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicZProbe
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicPolynomialPlaneMap

/-! The actual local plane map reads the three original logarithmic
coordinates on the original marked Z chart as a whole scheme arrow. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial HomogeneousLocalization
open WP.AlgebraicGeometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt
open scoped TensorProduct Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing

namespace WP.Geometry.GlobalConormal

open private markedProjLogGradedMap_relevant in actualMarkedLogarithmicPlaneMap

variable (K : Type) [Field K] {D : Type} [CommRing D]

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev B := ProjectiveSmoothing.Base K
private abbrev S := markedBaseRing K
private abbrev A := ProjectiveSmoothing.CoordinateRing K
private abbrev T := S K ⊗[B K] A K
private abbrev G (d : ℕ) := ((ProjectiveSmoothing.grading K) d).baseChange (S K)
private abbrev f : ProjectiveSmoothing.grading K →+*ᵍ G K :=
  gradedProjScalarMap (S := S K) (ProjectiveSmoothing.grading K)
private abbrev c := ProjectiveSmoothing.variableClass K (2 : Fin 3)
private abbrev θGround (θ : markedZRing K →+* D) : K →+* D :=
  θ.comp ((zGround K).comp (algebraMap K (S K)))

/-- The entire affine Z frame reads the original three homogeneous residue forms. -/
theorem originalMarkedZChart_logCoordinate (θ : markedZRing K →+* D) (i : Fin 3) :
    (θ.comp (markedConicZDehomogeneous K)) (markedProjLogCoordinate K i) =
      originalLogResidueValues (θ (zGround K (markedParameter K)))
        (θ (zCoordinate K 0)) (θ (zCoordinate K 1)) 1 i := by
  let ψ := θ.comp (markedConicZDehomogeneous K)
  let v (j : Fin 3) : T K := f K (ProjectiveSmoothing.variableClass K j)
  let t := markedParameter K
  have hx : ψ (v 0) = θ (zCoordinate K 0) :=
    congrArg θ (markedConicZDehomogeneous_variable K 0)
  have hy : ψ (v 1) = θ (zCoordinate K 1) :=
    congrArg θ (markedConicZDehomogeneous_variable K 1)
  have hz : ψ (v 2) = 1 := originalMarkedZChart_evaluation_active K θ
  have hS (s : S K) : ψ (algebraMap (S K) (T K) s) = θ (zGround K s) := by
    change θ (markedConicZDehomogeneous K (s ⊗ₜ[B K] (1 : A K))) = _
    rw [markedConicZDehomogeneous_tmul, map_one, map_one, mul_one]
  have ht : ψ (algebraMap (S K) (T K) (t + 1)) = θ (zGround K t) + 1 :=
    (hS (t + 1)).trans (by simp only [map_add, map_one])
  fin_cases i
  · change ψ (v 0 + v 1 - (t + 1) • v 2) =
      θ (zCoordinate K 0) + θ (zCoordinate K 1) - (θ (zGround K t) + 1) * 1
    rw [Algebra.smul_def, map_sub, map_add, map_mul, ht, hx, hy, hz]
  · change ψ (v 0 - t • v 2) = θ (zCoordinate K 0) - θ (zGround K t) * 1
    rw [Algebra.smul_def, map_sub, map_mul, hS, hx, hz]
  · change ψ (v 0 - v 2) = θ (zCoordinate K 0) - 1
    rw [map_sub, hx, hz]

private theorem zPlane_readout_ground (θ : markedZRing K →+* D) (a : K) :
    (θ.comp (markedConicZDehomogeneous K)) (markedProjLogGradedMap K (MvPolynomial.C a)) =
      θGround K θ a := by
  have h : markedProjLogGradedMap K (MvPolynomial.C a) =
      algebraMap (S K) (T K) (algebraMap K (S K) a) := by
    change MvPolynomial.aeval (markedProjLogCoordinate K)
      (MvPolynomial.map (algebraMap K (S K)) (MvPolynomial.C a)) = _
    rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
  rw [h]
  change θ (markedConicZDehomogeneous K
    (algebraMap K (S K) a ⊗ₜ[B K] (1 : A K))) = θ (zGround K (algebraMap K (S K) a))
  rw [markedConicZDehomogeneous_tmul, map_one, map_one, mul_one]

set_option maxHeartbeats 800000 in
-- Compare the actual scheme maps through the two homogeneous chart localizations.
/-- The whole actual plane map evaluated on an actual affine Z scheme probe. -/
theorem actualMarkedLogarithmicZChart_map (θ : markedZRing K →+* D) (k : Fin 3)
    (h : IsUnit ((θ.comp (markedConicZDehomogeneous K)) (markedProjLogCoordinate K k))) :
    Spec.map (CommRingCat.ofHom θ) ≫ markedZChart K ≫ actualMarkedLogarithmicPlaneMap K =
      projectiveCoordinateProbe (θGround K θ)
        (fun j => (θ.comp (markedConicZDehomogeneous K)) (markedProjLogCoordinate K j)) k h := by
  let ψ := θ.comp (markedConicZDehomogeneous K)
  let F := markedProjLogGradedMap K
  have hX (j : Fin 3) : F (MvPolynomial.X j) = markedProjLogCoordinate K j :=
    markedProjLogGradedMap_X K j
  have hF : IsUnit (ψ (F (MvPolynomial.X k))) := by rwa [hX]
  have h0 : ψ (f K (c K)) = 1 := originalMarkedZChart_evaluation_active K θ
  have hZ : IsUnit (ψ (f K (c K))) := by rw [h0]; exact isUnit_one
  let E := (actualMarkedLogarithmicProjIso K).hom
  let ρ := Spec.map (CommRingCat.ofHom θ)
  have hStart : ρ ≫ markedZChart K ≫ actualMarkedLogarithmicPlaneMap K =
      (ρ ≫ markedZChart K ≫ E) ≫ Proj.map F (markedProjLogGradedMap_relevant K) := by
    simp only [E, F, actualMarkedLogarithmicPlaneMap, Category.assoc]
  rw [hStart]
  have hProbe : ρ ≫ markedZChart K ≫ E =
      homogeneousCoordinateProbe (G K) ψ (f K (c K))
        ((f K).map_mem (ProjectiveSmoothing.variableClass_degree_one K 2))
        Nat.zero_lt_one hZ := originalMarkedZChart_probe K θ
  rw [hProbe]
  rw [homogeneousCoordinateProbe_overlap (G K) ψ (f K (c K)) (F (MvPolynomial.X k))
    ((f K).map_mem (ProjectiveSmoothing.variableClass_degree_one K 2))
    (F.map_mem (MvPolynomial.isHomogeneous_X K k)) Nat.zero_lt_one Nat.zero_lt_one hZ hF]
  rw [homogeneousCoordinateProbe_graded_map_alongAlgebras (G K) ψ
    (θGround K θ) F (markedProjLogGradedMap_relevant K) (zPlane_readout_ground K θ) k hF]
  simp only [hX]
  rfl

end WP.Geometry.GlobalConormal
