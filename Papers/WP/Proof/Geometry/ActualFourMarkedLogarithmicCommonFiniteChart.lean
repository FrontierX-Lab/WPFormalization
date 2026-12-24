import Papers.WP.Proof.Geometry.ActualLocalizedMarkedCoordinateFactors

/-! The original whole marked conic normalization on the common finite
affine part and on the actual infinity neighborhood. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Polynomial
open WP.Geometry.OriginalMarkedCartier WP.Geometry.SmoothParameterChanges
open WP.Geometry.ActualMarkedCoordinates WP.Geometry.MarkedCoordinateFactors

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K] {S : Type} [CommRing S] (φ : BaseRing K →+* S)

private theorem conicProbe_to_original (i : Fin 3) (b : Bool) (r : S) :
    conicProbe K φ i b r ≫ Prestable.familyToOriginal K (toMarkedBase K i) =
      Spec.map (CommRingCat.ofHom (eval₂RingHom (φ.comp (markedRingMap K i)) r)) ≫
        markedPolynomialChart K b := by
  rw [conicProbe, curveChart, Category.assoc, Category.assoc, polynomialChart_toOriginal,
    ← Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    simp
  · simp

/-- The original Y-chart coordinates over the common finite affine chart. -/
def markedLogCommonFiniteCoordinate (u : S) (i : Fin 3) : S :=
  ![φ ((SmoothBaseP1.parameterUnit K)⁻¹).val * u, u,
    φ ((parameterUnit K 2)⁻¹).val * (1 - u)] i

private theorem markedLogCommonFinite_normalization (u : S) (i : Fin 3) :
    conicProbe K φ i true (markedLogCommonFiniteCoordinate K φ u i) ≫
        (normalization K i).hom =
      commonProbe K φ false u := by
  fin_cases i
  · change conicProbe K φ 0 true (φ ((SmoothBaseP1.parameterUnit K)⁻¹).val * u) ≫
      (normalization K 0).hom = _
    rw [zero_normalization]
    apply congrArg (commonProbe K φ false)
    change φ (SmoothBaseP1.parameter K) * (φ ((SmoothBaseP1.parameterUnit K)⁻¹).val * u) = u
    let t := SmoothBaseP1.parameterUnit K
    have ht : t.val = SmoothBaseP1.parameter K := SmoothBaseP1.parameterUnit_val K
    have hInv : t.val * (t⁻¹).val = 1 := t.val_inv
    rw [← ht]
    change φ t.val * (φ (t⁻¹).val * u) = u
    rw [← mul_assoc, ← map_mul, hInv, map_one, one_mul]
  · change conicProbe K φ 1 true u ≫ (normalization K 1).hom = _
    exact reciprocal_normalization K φ true u
  · change conicProbe K φ 2 true (φ ((parameterUnit K 2)⁻¹).val * (1 - u)) ≫
      (normalization K 2).hom = _
    rw [reflected_finite_normalization]
    apply congrArg (commonProbe K φ false)
    change 1 - φ (1 - SmoothBaseP1.parameter K) * (φ ((parameterUnit K 2)⁻¹).val * (1 - u)) = u
    have h : (parameterUnit K 2).val = 1 - SmoothBaseP1.parameter K := parameterUnit_coe K 2
    let w := parameterUnit K 2
    have hInv : w.val * (w⁻¹).val = 1 := w.val_inv
    rw [← h, ← mul_assoc, ← map_mul, hInv, map_one, one_mul, sub_sub_cancel]

/-- The whole common finite affine chart factors through each original
marked conic's Y chart by its actual normalized coordinate. -/
theorem markedLogCommonFiniteChart_to_original (u : S) (i : Fin 3) :
    commonProbe K φ false u ≫ (normalization K i).inv ≫
        Prestable.familyToOriginal K (toMarkedBase K i) =
      Spec.map (CommRingCat.ofHom (eval₂RingHom (φ.comp (markedRingMap K i))
        (markedLogCommonFiniteCoordinate K φ u i))) ≫ markedPolynomialChart K true := by
  rw [← markedLogCommonFinite_normalization K φ u i, Category.assoc,
    Iso.hom_inv_id_assoc, conicProbe_to_original]

/-- The original X-chart coordinates over the infinity neighborhood.
The localization keeps the point at infinity. -/
def markedLogCommonInfinityCoordinate (v : S) (w : Sˣ) (i : Fin 3) : S :=
  ![v, φ (SmoothBaseP1.parameter K) * v, v * (w⁻¹).val] i

private theorem markedLogCommonInfinity_normalization [IsDomain S] (v : S) (hv : v ≠ 0)
    (w : Sˣ) (hw : w.val = v - 1) (i : Fin 3) :
    conicProbe K φ i false (markedLogCommonInfinityCoordinate K φ v w i) ≫
        (normalization K i).hom =
      commonProbe K φ true v := by
  fin_cases i
  · change conicProbe K φ 0 false v ≫ (normalization K 0).hom = _
    exact zero_normalization K φ false v
  · change conicProbe K φ 1 false (φ (SmoothBaseP1.parameter K) * v) ≫
      (normalization K 1).hom = _
    rw [reciprocal_normalization]
    apply congrArg (commonProbe K φ true)
    change φ ((SmoothBaseP1.parameterUnit K)⁻¹).val * (φ (SmoothBaseP1.parameter K) * v) = v
    let t := SmoothBaseP1.parameterUnit K
    have ht : t.val = SmoothBaseP1.parameter K := SmoothBaseP1.parameterUnit_val K
    have hInv : (t⁻¹).val * t.val = 1 := t.inv_val
    rw [← ht]
    change φ (t⁻¹).val * (φ t.val * v) = v
    rw [← mul_assoc, ← map_mul, hInv, map_one, one_mul]
  · change conicProbe K φ 2 false (v * (w⁻¹).val) ≫ (normalization K 2).hom = _
    rw [reflected_infinite_normalization]
    change probe K (BaseRing K) (SmoothBaseP1.parameterMap K) φ true (v * (w⁻¹).val) ≫
      (P1AffineSymmetries.relativeReflectionIso K (BaseRing K)
        (SmoothBaseP1.parameterMap K)).hom =
      probe K (BaseRing K) (SmoothBaseP1.parameterMap K) φ true v
    rw [← probe_reflection_infinity K (BaseRing K) (SmoothBaseP1.parameterMap K) φ v hv w hw,
      Category.assoc, reflection_twice, Category.comp_id]

/-- The whole common infinity neighborhood factors through each actual
marked conic's X chart by its original normalized coordinate. -/
theorem markedLogCommonInfinityChart_to_original [IsDomain S] (v : S) (hv : v ≠ 0)
    (w : Sˣ) (hw : w.val = v - 1) (i : Fin 3) :
    commonProbe K φ true v ≫ (normalization K i).inv ≫
        Prestable.familyToOriginal K (toMarkedBase K i) =
      Spec.map (CommRingCat.ofHom (eval₂RingHom (φ.comp (markedRingMap K i))
        (markedLogCommonInfinityCoordinate K φ v w i))) ≫ markedPolynomialChart K false := by
  rw [← markedLogCommonInfinity_normalization K φ v hv w hw i, Category.assoc,
    Iso.hom_inv_id_assoc, conicProbe_to_original]

end WP.Geometry.GlobalConormal
