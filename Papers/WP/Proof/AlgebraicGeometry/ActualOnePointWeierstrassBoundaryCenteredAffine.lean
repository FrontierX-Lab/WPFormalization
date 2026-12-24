import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartAlgebras

/-! The literal affine ring of the boundary cubic in coordinates centered at its node. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {K : Type*} [CommRing K] (r : K)

/-- The centered affine equation is `y² = u² (u + d)`. -/
def boundaryCenteredPolynomial (d : K) : Polynomial (Polynomial K) :=
  X ^ 2 - C ((X : Polynomial K) ^ 2 * (X + C d))

abbrev boundaryCenteredAlgebra (d : K) := AdjoinRoot (boundaryCenteredPolynomial d)

abbrev boundaryCenteredU (d : K) : boundaryCenteredAlgebra d :=
  AdjoinRoot.of (boundaryCenteredPolynomial d) X

abbrev boundaryCenteredY (d : K) : boundaryCenteredAlgebra d :=
  AdjoinRoot.root (boundaryCenteredPolynomial d)

theorem boundaryCentered_relation (d : K) :
    boundaryCenteredY d ^ 2 = boundaryCenteredU d ^ 2 *
      (boundaryCenteredU d + algebraMap K (boundaryCenteredAlgebra d) d) := by
  apply sub_eq_zero.mp
  let a : Polynomial K →+* boundaryCenteredAlgebra d :=
    algebraMap (Polynomial K) (boundaryCenteredAlgebra d)
  have h : (X ^ 2 - C ((X : Polynomial K) ^ 2 * (X + C d))).eval₂ a
      (boundaryCenteredY d) = 0 := AdjoinRoot.eval₂_root (boundaryCenteredPolynomial d)
  have hU : a X = boundaryCenteredU d := rfl
  have hC : a (C d) = algebraMap K (boundaryCenteredAlgebra d) d := rfl
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_mul, map_pow, map_add, hU, hC] at h
  exact h

private abbrev R := zChartAlgebra (-3 * r ^ 2) (2 * r ^ 3)
private abbrev C₀ := boundaryCenteredAlgebra (3 * r)
private abbrev x := AdjoinRoot.of (zChartPolynomial (-3 * r ^ 2) (2 * r ^ 3)) X
private abbrev y := AdjoinRoot.root (zChartPolynomial (-3 * r ^ 2) (2 * r ^ 3))

private def toCentered : R r →+* C₀ r :=
  let u := boundaryCenteredU (3 * r) + algebraMap K (C₀ r) r
  let a := eval₂RingHom (algebraMap K (C₀ r)) u
  AdjoinRoot.lift a (boundaryCenteredY (3 * r)) (by
    have hX : a X = u := eval₂_X _ _
    have hC (b : K) : a (C b) = algebraMap K (C₀ r) b := eval₂_C _ _
    rw [zChartPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
      map_add, map_add, map_pow, map_mul, hX, hC, hC, boundaryCentered_relation]
    dsimp only [u]
    simp only [map_mul, map_pow, map_neg, map_ofNat]
    ring)

private def fromCentered : C₀ r →+* R r :=
  let u := x r - algebraMap K (R r) r
  let a := eval₂RingHom (algebraMap K (R r)) u
  AdjoinRoot.lift a (y r) (by
    let b : Polynomial K →+* R r := algebraMap (Polynomial K) (R r)
    have hX₁ : b X = x r := rfl
    have hC₁ (c : K) : b (C c) = algebraMap K (R r) c := rfl
    have h : y r ^ 2 = b ((X : Polynomial K) ^ 3 + C (-3 * r ^ 2) * X + C (2 * r ^ 3)) :=
      zChartPolynomial_relation (-3 * r ^ 2) (2 * r ^ 3)
    rw [map_add, map_add, map_pow, map_mul, hX₁, hC₁, hC₁] at h
    have hX₂ : a X = u := eval₂_X _ _
    have hC₂ (c : K) : a (C c) = algebraMap K (R r) c := eval₂_C _ _
    rw [boundaryCenteredPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
      map_mul, map_pow, map_add, hX₂, hC₂, h]
    dsimp only [u]
    simp only [map_mul, map_pow, map_neg, map_ofNat]
    ring)

private theorem toCentered_x :
    toCentered r (x r) = boundaryCenteredU (3 * r) + algebraMap K (C₀ r) r := by
  rw [toCentered, AdjoinRoot.lift_of]
  exact eval₂_X _ _

private theorem toCentered_y : toCentered r (y r) = boundaryCenteredY (3 * r) := by
  rw [toCentered, AdjoinRoot.lift_root]

private theorem toCentered_ground (a : K) :
    toCentered r (algebraMap K (R r) a) = algebraMap K (C₀ r) a := by
  change toCentered r (AdjoinRoot.of _ (C a)) = _
  rw [toCentered, AdjoinRoot.lift_of]
  exact eval₂_C _ _

private theorem fromCentered_u :
    fromCentered r (boundaryCenteredU (3 * r)) = x r - algebraMap K (R r) r := by
  rw [fromCentered, AdjoinRoot.lift_of]
  exact eval₂_X _ _

private theorem fromCentered_y : fromCentered r (boundaryCenteredY (3 * r)) = y r := by
  rw [fromCentered, AdjoinRoot.lift_root]

private theorem fromCentered_ground (a : K) :
    fromCentered r (algebraMap K (C₀ r) a) = algebraMap K (R r) a := by
  change fromCentered r (AdjoinRoot.of _ (C a)) = _
  rw [fromCentered, AdjoinRoot.lift_of]
  exact eval₂_C _ _

private theorem fromCentered_comp : (fromCentered r).comp (toCentered r) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change fromCentered r (toCentered r (algebraMap K (R r) a)) = algebraMap K (R r) a
      rw [toCentered_ground, fromCentered_ground]
    · change fromCentered r (toCentered r (x r)) = x r
      rw [toCentered_x, map_add, fromCentered_u, fromCentered_ground, sub_add_cancel]
  · change fromCentered r (toCentered r (y r)) = y r
    rw [toCentered_y, fromCentered_y]

private theorem toCentered_comp : (toCentered r).comp (fromCentered r) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change toCentered r (fromCentered r (algebraMap K (C₀ r) a)) = algebraMap K (C₀ r) a
      rw [fromCentered_ground, toCentered_ground]
    · change toCentered r (fromCentered r (boundaryCenteredU (3 * r))) = boundaryCenteredU (3 * r)
      rw [fromCentered_u, map_sub, toCentered_x, toCentered_ground, add_sub_cancel_right]
  · change toCentered r (fromCentered r (boundaryCenteredY (3 * r))) = boundaryCenteredY (3 * r)
    rw [fromCentered_y, toCentered_y]

/-- The original affine boundary chart is literally its centered short equation algebra. -/
def boundaryCenteredEquiv :
    zChartAlgebra (-3 * r ^ 2) (2 * r ^ 3) ≃+* boundaryCenteredAlgebra (3 * r) := by
  have left : Function.LeftInverse (fromCentered r) (toCentered r) :=
    RingHom.congr_fun (fromCentered_comp r)
  have right : Function.RightInverse (fromCentered r) (toCentered r) :=
    RingHom.congr_fun (toCentered_comp r)
  exact RingEquiv.ofBijective (toCentered r) ⟨left.injective, right.surjective⟩

theorem boundaryCenteredEquiv_ground (a : K) :
    boundaryCenteredEquiv r (algebraMap K (R r) a) = algebraMap K (C₀ r) a :=
  toCentered_ground r a

theorem boundaryCenteredEquiv_x :
    boundaryCenteredEquiv r (x r) = boundaryCenteredU (3 * r) + algebraMap K (C₀ r) r :=
  toCentered_x r

theorem boundaryCenteredEquiv_y :
    boundaryCenteredEquiv r (y r) = boundaryCenteredY (3 * r) :=
  toCentered_y r

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
