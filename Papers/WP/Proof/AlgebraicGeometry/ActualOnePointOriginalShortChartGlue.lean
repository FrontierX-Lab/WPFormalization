import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartGenerators
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedAffineOverlap

/-! The two normalized coordinate presentations agree on the actual Proj chart overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry HomogeneousLocalization MvPolynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R)

/-- The three actual ratios and the ground ring determine a chart homomorphism. -/
theorem chartDehomogenize_eq_of_readouts {S : Type*} [CommRing S] (j : Fin 3)
    (g : chartRing R A B j →+* S) (f : R →+* S) (w : Fin 3 → S)
    (hw : w j = 1) (hEq : eval₂Hom f w (equation R A B) = 0)
    (hGround : ∀ r, g (chartGround R A B j r) = f r)
    (hCoordinate : ∀ i, g (chartCoordinate R A B j i) = w i) :
    g = chartDehomogenize R A B j f w hw hEq := by
  have he : g.comp (chartEval R A B j) = eval₂Hom f w := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, chartEval_C, eval₂Hom_C, hGround]
    · intro i
      simp only [RingHom.comp_apply, chartEval_X, eval₂Hom_X', hCoordinate]
  apply RingHom.ext
  intro b
  obtain ⟨p,rfl⟩ := chartEval_surjective R A B j b
  exact congrArg (fun F : Ambient R →+* S => F p)
    (he.trans (chartDehomogenize_comp_chartEval R A B j f w hw hEq).symm)

variable {S : Type*} [CommRing S] (f : R →+* S) (x y u v : S)

private abbrev markedValues : Fin 3 → S := ![u,1,v]
private abbrev affineValues : Fin 3 → S := ![x,y,1]

private def overlapQuotientEvaluation (h : eval₂Hom f (affineValues x y) (equation R A B) = 0) :
    CoordinateRing R A B →+* S := by
  refine Ideal.Quotient.lift _ (eval₂Hom f (affineValues x y)) ?_
  intro p hp
  have hKer : equationIdeal R A B ≤ RingHom.ker (eval₂Hom f (affineValues x y)) :=
    (Ideal.span_singleton_le_iff_mem _).mpr h
  exact hKer hp

private theorem overlapQuotientEvaluation_coordinate
    (h : eval₂Hom f (affineValues x y) (equation R A B) = 0) (i : Fin 3) :
    overlapQuotientEvaluation R A B f x y h (variableClass R A B i) = affineValues x y i :=
  eval₂Hom_X' _ _ _

/-- The literal transition `u*y=x` and `v*y=1` factors both chart maps
through their genuine homogeneous localization at `Y*Z`. -/
theorem exists_markAffineOverlapEvaluation
    (hU : u * y = x) (hV : v * y = 1)
    (hZ : eval₂Hom f (affineValues x y) (equation R A B) = 0)
    (hY : eval₂Hom f (markedValues u v) (equation R A B) = 0) :
    ∃ θ : markAffineOverlapRing R A B →+* S,
      θ.comp (markIntoAffineOverlap R A B) = chartDehomogenize R A B 1 f (markedValues u v) rfl hY ∧
      θ.comp (affineIntoMarkOverlap R A B) =
        chartDehomogenize R A B 2 f (affineValues x y) rfl hZ := by
  let D := CoordinateRing R A B
  let P := markAffineOverlapElement R A B
  let F := overlapQuotientEvaluation R A B f x y hZ
  have hCoord (i : Fin 3) : F (variableClass R A B i) = affineValues x y i :=
    overlapQuotientEvaluation_coordinate R A B f x y hZ i
  have hProduct : F P = y := by
    change F (variableClass R A B 1 * variableClass R A B 2) = y
    rw [map_mul, hCoord, hCoord]
    simp [affineValues]
  have hInv : F P * v = 1 := by rw [hProduct, mul_comm]; exact hV
  let E := Localization.awayLift F P (isUnit_iff_exists_inv.mpr ⟨v, hInv⟩)
  let θ : markAffineOverlapRing R A B →+* S := E.comp (algebraMap _ (Localization.Away P))
  have hOnGround (c : R) :
      θ (fromZeroRingHom (grading R A B) (Submonoid.powers P)
        (algebraMap R (grading R A B 0) c)) = f c := by
    change E (algebraMap D (Localization.Away P) (algebraMap R D c)) = f c
    rw [IsLocalization.Away.lift_eq]
    exact eval₂Hom_C _ _ _
  have hOnCoordinate (j k : Fin 3) (hjk : P = variableClass R A B j * variableClass R A B k)
      (i : Fin 3) :
      θ (awayMap (grading R A B) (variableClass_degree_one R A B k) hjk
        (chartCoordinate R A B j i)) =
        affineValues x y i * affineValues x y k * v := by
    change E (awayMap (grading R A B) (variableClass_degree_one R A B k) hjk
      (chartCoordinate R A B j i)).val = _
    rw [chartCoordinate, Away.mk, val_awayMap_mk, Localization.awayLift_mk (hv := hInv)]
    simp only [map_mul, pow_one, hCoord]
  have hDehom (j k : Fin 3) (hjk : P = variableClass R A B j * variableClass R A B k)
      (w : Fin 3 → S) (hw : w j = 1) (hEq : eval₂Hom f w (equation R A B) = 0)
      (hCoordinates : ∀ i, affineValues x y i * affineValues x y k * v = w i) :
      θ.comp (awayMap (grading R A B) (variableClass_degree_one R A B k) hjk) =
        chartDehomogenize R A B j f w hw hEq := by
    apply chartDehomogenize_eq_of_readouts
    · intro r
      simp only [RingHom.comp_apply, chartGround, awayMap_fromZeroRingHom]
      exact hOnGround r
    · intro i
      exact (hOnCoordinate j k hjk i).trans (hCoordinates i)
  refine ⟨θ,hDehom 1 2 rfl (markedValues u v) rfl hY ?_,
    hDehom 2 1 (mul_comm _ _) (affineValues x y) rfl hZ ?_⟩
  · intro i
    fin_cases i
    · change x * 1 * v = u
      rw [mul_one, ← hU, mul_assoc, mul_comm y v, hV, mul_one]
    · change y * 1 * v = 1
      rwa [mul_one, mul_comm]
    · change (1 : S) * 1 * v = v
      rw [one_mul, one_mul]
  · intro i
    change affineValues x y i * y * v = affineValues x y i
    rw [mul_assoc, mul_comm y v, hV, mul_one]

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
