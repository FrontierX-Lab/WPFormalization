import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNativeResidues
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicZPlaneReadout
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicGlobalPlaneMap
import Papers.WP.Proof.Geometry.ActualFourMarkedLogCutInNodeChart

/-! The genuine globally glued logarithmic plane morphism evaluates on
each of the nine original affine chart probes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial
open WP.AlgebraicGeometry WP.Geometry.GlobalFourMarked WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K] {D : Type} [CommRing D]

private abbrev S := markedBaseRing K
private abbrev P := Polynomial (S K)

private theorem map_logarithmicResidueValues {R : Type} [CommRing R] (θ : R →+* D)
    (t x y z : R) (l : Fin 3) :
    θ (originalLogResidueValues t x y z l) =
      originalLogResidueValues (θ t) (θ x) (θ y) (θ z) l := by
  fin_cases l <;> simp [originalLogResidueValues]

private abbrev polynomialResidueValues (w : Bool) (l : Fin 3) : P K :=
  originalLogResidueValues (C (markedParameter K))
    (infinityRatioValues K w 0) (infinityRatioValues K w 1) (infinityRatioValues K w 2) l

private theorem localOriginalLogarithmicPolynomialChart_probe (w : Bool) (θ : P K →+* D)
    (k : Fin 3) (hk : IsUnit (θ (polynomialResidueValues K w k))) :
    Spec.map (CommRingCat.ofHom θ) ≫ markedPolynomialChart K w ≫ actualMarkedLogarithmicPlaneMap K =
      projectiveCoordinateProbe ((θ.comp C).comp (algebraMap K (S K)))
        (fun l => θ (polynomialResidueValues K w l)) k hk := by
  let φ : S K →+* D := θ.comp C
  let z := θ (X : P K)
  have he : eval₂RingHom φ z = θ := by
    apply Polynomial.ringHom_ext
    · intro a
      change eval₂ φ z (C a) = φ a
      exact Polynomial.eval₂_C φ z
    · exact Polynomial.eval₂_X φ z
  have hRead (l : Fin 3) : originalMarkedPolynomialEvaluation K φ w z
      (markedProjLogCoordinate K l) = θ (polynomialResidueValues K w l) := by
    rw [originalMarkedPolynomialEvaluation_logCoordinate, map_logarithmicResidueValues]
    let t : P K := C (markedParameter K)
    cases w
    · change originalLogResidueValues (θ t) 1 (θ t * z ^ 2) z l =
        originalLogResidueValues (θ t) (θ 1) (θ (t * X ^ 2)) (θ X) l
      simp only [map_one, map_mul, map_pow, z]
    · change originalLogResidueValues (θ t) (θ t * z ^ 2) 1 z l =
        originalLogResidueValues (θ t) (θ (t * X ^ 2)) (θ 1) (θ X) l
      simp only [map_one, map_mul, map_pow, z]
  have hk' : IsUnit (originalMarkedPolynomialEvaluation K φ w z (markedProjLogCoordinate K k)) :=
    (hRead k).symm ▸ hk
  simpa only [he, hRead] using actualMarkedLogarithmicPolynomialChart_map K φ w z k hk'

private abbrev nativeResidueGround {j : Fin 3} (θ : nativeRing K j →+* D) : K →+* D :=
  (θ.comp (nativeGroundMap K j)).comp (algebraMap K (S K))

private theorem originalProbe_congr {φ ψ : K →+* D} {x y : Fin 3 → D}
    (k : Fin 3) (hφ : φ = ψ) (hx : x = y) (hxk : IsUnit (x k)) (hyk : IsUnit (y k)) :
    projectiveCoordinateProbe φ x k hxk = projectiveCoordinateProbe ψ y k hyk := by
  subst ψ
  subst y
  rfl

private theorem localOriginalLogarithmicNativeChart_probe (j : Fin 3)
    (θ : nativeRing K j →+* D) (k : Fin 3)
    (hk : IsUnit (θ (localNativeLogarithmicResidueValues K j k))) :
    Spec.map (CommRingCat.ofHom θ) ≫ nativeChart K j ≫ actualMarkedLogarithmicPlaneMap K =
      projectiveCoordinateProbe (nativeResidueGround K θ)
        (fun l => θ (localNativeLogarithmicResidueValues K j l)) k hk := by
  fin_cases j
  · exact localOriginalLogarithmicPolynomialChart_probe K false θ k hk
  · exact localOriginalLogarithmicPolynomialChart_probe K true θ k hk
  · have hRead (l : Fin 3) : (θ.comp (markedConicZDehomogeneous K)) (markedProjLogCoordinate K l) =
        θ (localNativeLogarithmicResidueValues K 2 l) := by
      rw [originalMarkedZChart_logCoordinate, localNativeLogarithmicResidueValues,
        map_logarithmicResidueValues]
      exact congrArg (fun z => originalLogResidueValues
        (θ (zGround K (markedParameter K))) (θ (zCoordinate K 0)) (θ (zCoordinate K 1)) z l)
        (map_one θ).symm
    have hk' : IsUnit ((θ.comp (markedConicZDehomogeneous K)) (markedProjLogCoordinate K k)) :=
      (hRead k).symm ▸ hk
    have hGround : θ.comp ((zGround K).comp (algebraMap K (S K))) =
        nativeResidueGround K (j := 2) θ := RingHom.ext (fun _ => rfl)
    let f := Spec.map (CommRingCat.ofHom θ) ≫ markedZChart K ≫ actualMarkedLogarithmicPlaneMap K
    let x := fun l => (θ.comp (markedConicZDehomogeneous K)) (markedProjLogCoordinate K l)
    let y := fun l => θ (localNativeLogarithmicResidueValues K 2 l)
    let φ := θ.comp ((zGround K).comp (algebraMap K (S K)))
    let ψ := nativeResidueGround K (j := 2) θ
    have hMap : f = projectiveCoordinateProbe φ x k hk' :=
      actualMarkedLogarithmicZChart_map K θ k hk'
    have hProbe : projectiveCoordinateProbe φ x k hk' = projectiveCoordinateProbe ψ y k hk :=
      originalProbe_congr K k hGround (funext hRead) hk' hk
    change f = projectiveCoordinateProbe ψ y k hk
    exact hMap.trans hProbe

/-- The original global map, read as a whole scheme arrow on a native affine
probe, evaluates the correctly permuted native logarithmic residues. -/
theorem actualFourMarkedLogarithmicNativeChart_probe (i j : Fin 3)
    (θ : nativeRing K j →+* D) (k : Fin 3)
    (hk : IsUnit (θ (nativeLogarithmicResidueValues K i j k))) :
    Spec.map (CommRingCat.ofHom θ) ≫ originalLogCutChart K i j ≫
      actualFourMarkedLogarithmicPlaneMap K =
      projectiveCoordinateProbe (nativeResidueGround K θ)
        (fun l => θ (nativeLogarithmicResidueValues K i j l)) k hk := by
  let x := fun l => θ (localNativeLogarithmicResidueValues K j l)
  let a := markedLogCoordinatePermutation i k
  have hA : IsUnit (x a) := hk
  calc
    _ = (Spec.map (CommRingCat.ofHom θ) ≫ nativeChart K j ≫
        actualMarkedLogarithmicPlaneMap K) ≫ markedLogPlanePermute K i := by
      let s := Spec.map (CommRingCat.ofHom θ)
      let U := nativeChart K j
      let l := localInclusion K i
      let F := actualFourMarkedLogarithmicPlaneMap K
      let P := actualMarkedLogarithmicPlaneMap K
      let e := markedLogPlanePermute K i
      calc
        _ = s ≫ ((U ≫ l) ≫ F) := rfl
        _ = s ≫ (U ≫ (l ≫ F)) := congrArg (s ≫ ·) (Category.assoc U l F)
        _ = s ≫ (U ≫ (P ≫ e)) := congrArg (fun v => s ≫ U ≫ v)
          ((actualFourMarkedLogarithmicPlaneMap_local K i).trans rfl)
        _ = _ := ((Category.assoc s (U ≫ P) e).trans
          (congrArg (s ≫ ·) (Category.assoc U P e))).symm
    _ = projectiveCoordinateProbe (nativeResidueGround K θ) x a hA ≫ markedLogPlanePermute K i := by
      rw [localOriginalLogarithmicNativeChart_probe K j θ a hA]
    _ = _ := projectiveCoordinateProbe_markedLogPlanePermute K (nativeResidueGround K θ) x i k hA

end WP.Geometry.GlobalConormal
