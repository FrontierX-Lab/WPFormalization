import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicGenericDescent
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicParameterReadout
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicPolynomialPlaneMap
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicProjPermutation

/-! The original marked conics glue to a single map to the fixed projective
plane through their actual ordered residue coordinates. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial
open WP.AlgebraicGeometry WP.Geometry.GlobalFourMarked WP.Geometry.OriginalMarkedCartier
open WP.Geometry.SmoothParameterChanges WP.Geometry.RelativeP1 WP.Geometry.ActualMarkedCoordinates

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] markedLogCommonBase_isDomain

private abbrev D := FractionRing (LaurentPolynomial (BaseRing K))
private abbrev S := markedBaseRing K
private abbrev R := BaseRing K
private abbrev Q := Proj (MvPolynomial.homogeneousSubmodule (Fin 3) K)
private abbrev φ : R K →+* D K := genericRelativeBaseMap (R K)
private abbrev u : D K := genericRelativeFiniteCoordinate (R K)
private abbrev t : (D K)ˣ := markedLogCommonParameterUnit K (φ K)
private abbrev w : (D K)ˣ := markedLogCommonComplementUnit K (φ K)
private abbrev θ (i : Fin 3) : S K →+* D K := (φ K).comp (markedRingMap K i)
private abbrev s (i : Fin 3) : D K := markedLogCommonFiniteCoordinate K (φ K) (u K) i
private abbrev k (i : Fin 3) : (D K)ˣ := ![t K, t K, w K] i
private abbrev ψ (i : Fin 3) := originalMarkedPolynomialEvaluation K (θ K i) true (s K i)
private abbrev localCoord (i j : Fin 3) : D K := ψ K i (markedProjLogCoordinate K j)
private abbrev commonCoord (j : Fin 3) : D K := commonFiniteLogResidueValues (t K).val (u K) j
private abbrev ℓ : K →+* D K := (φ K).comp (SmoothParameterChanges.coefficientMap K)

private theorem markedLogPermutation_eq (i j : Fin 3) :
    markedLogCoordinatePermutation i j = originalLogResidueIndex i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem localCoord_scale (i j : Fin 3) :
    (k K i).val * localCoord K i (markedLogCoordinatePermutation i j) = commonCoord K j := by
  rw [markedLogPermutation_eq]
  unfold localCoord ψ
  rw [originalMarkedPolynomialEvaluation_logCoordinate]
  change (k K i).val * originalLogResidueValues ((θ K i) (markedParameter K))
    ((θ K i) (markedParameter K) * (s K i) ^ 2) 1 (s K i) (originalLogResidueIndex i j) = _
  have hk : (k K i).val = ![(t K).val, (t K).val, (w K).val] i := by
    fin_cases i <;> rfl
  have hs : s K i = ![u K * ((t K)⁻¹).val, u K, (1 - u K) * ((w K)⁻¹).val] i :=
    markedLogCommonFiniteCoordinate_units K (φ K) (u K) i
  rw [hk, markedLogCommonMappedParameter K (φ K) i, hs]
  exact originalLogResidue_finite (t K) (w K) (markedLogCommonComplementUnit_val K (φ K)) (u K) i j

private theorem commonCoord_unit : IsUnit (commonCoord K 2) := by
  change IsUnit (u K * (u K - 1))
  exact (genericRelativeFiniteCoordinate_isUnit (R K)).mul
    (isUnit_iff_ne_zero.mpr (genericRelativeFiniteCoordinate_sub_one_ne_zero (R K)))

private theorem localCoord_unit (i : Fin 3) :
    IsUnit (localCoord K i (markedLogCoordinatePermutation i 2)) := by
  have h : IsUnit ((k K i).val * localCoord K i (markedLogCoordinatePermutation i 2)) := by
    rw [localCoord_scale]
    exact commonCoord_unit K
  exact ((Commute.all _ _).isUnit_mul_iff.mp h).2

private theorem markedLog_coefficients (i : Fin 3) :
    (θ K i).comp (algebraMap K (S K)) = ℓ K := by
  apply RingHom.ext
  intro a
  change φ K (markedRingMap K i (algebraMap K (S K) a)) =
    φ K (SmoothParameterChanges.coefficientMap K a)
  rw [markedLogCommon_ground]

private theorem planeProbe_congr (a b : Fin 3 → D K) (h : a = b)
    (ha : IsUnit (a 2)) (hb : IsUnit (b 2)) :
    projectiveCoordinateProbe (ℓ K) a 2 ha = projectiveCoordinateProbe (ℓ K) b 2 hb := by
  subst b
  rfl

private theorem commonPlaneProbe_local (i : Fin 3) :
    genericRelativeLineProbe K (R K) (SmoothBaseP1.parameterMap K) ≫
      originalLogarithmicCommonMap K (actualMarkedLogarithmicLocalMap K) i =
    projectiveCoordinateProbe (ℓ K) (commonCoord K) 2 (commonCoord_unit K) := by
  have hc : genericRelativeLineProbe K (R K) (SmoothBaseP1.parameterMap K) ≫
      (normalization K i).inv ≫ Prestable.familyToOriginal K (toMarkedBase K i) =
        Spec.map (CommRingCat.ofHom (eval₂RingHom (θ K i) (s K i))) ≫
          markedPolynomialChart K true := by
    rw [genericRelativeLineProbe_as_finite]
    exact markedLogCommonFiniteChart_to_original K (φ K) (u K) i
  calc
    _ = (genericRelativeLineProbe K (R K) (SmoothBaseP1.parameterMap K) ≫
        (normalization K i).inv ≫ Prestable.familyToOriginal K (toMarkedBase K i)) ≫
          actualMarkedLogarithmicLocalMap K i := by
      simp only [originalLogarithmicCommonMap, Category.assoc]
    _ = (Spec.map (CommRingCat.ofHom (eval₂RingHom (θ K i) (s K i))) ≫
        markedPolynomialChart K true ≫ actualMarkedLogarithmicPlaneMap K) ≫
          markedLogPlanePermute K i := by
      rw [hc, actualMarkedLogarithmicLocalMap]
      simp only [Category.assoc]
    _ = projectiveCoordinateProbe (ℓ K) (fun j => localCoord K i
        (markedLogCoordinatePermutation i j)) 2 (localCoord_unit K i) := by
      rw [actualMarkedLogarithmicPolynomialChart_map K (θ K i) true (s K i)
        (markedLogCoordinatePermutation i 2) (localCoord_unit K i), markedLog_coefficients]
      exact projectiveCoordinateProbe_markedLogPlanePermute K (ℓ K) (localCoord K i) i 2
        (localCoord_unit K i)
    _ = _ := by
      rw [← projectiveCoordinateProbe_unit_smul (ℓ K)
        (fun j => localCoord K i (markedLogCoordinatePermutation i j))
        2 (localCoord_unit K i) (k K i)]
      have hy : (fun j => (k K i).val * localCoord K i (markedLogCoordinatePermutation i j)) =
          commonCoord K := funext (localCoord_scale K i)
      exact planeProbe_congr K _ _ hy _ _

/-- The single genuine logarithmic-plane morphism of the original
marked family, with the actual local marked maps as its restrictions. -/
def actualFourMarkedLogarithmicPlaneMap : Total K ⟶ Q K :=
  actualLogarithmicMapDescendOfGeneric K (actualMarkedLogarithmicLocalMap K)
    (fun i => (commonPlaneProbe_local K i).trans (commonPlaneProbe_local K 0).symm)

@[reassoc] theorem actualFourMarkedLogarithmicPlaneMap_local (i : Fin 3) :
    localInclusion K i ≫ actualFourMarkedLogarithmicPlaneMap K =
      actualMarkedLogarithmicLocalMap K i := by
  exact localInclusion_actualLogarithmicMapDescend K _ _ i

end WP.Geometry.GlobalConormal
