import Papers.WP.Proof.AlgebraicGeometry.ActualDisjointStableBranchedCover
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeLaurentCoordinates

/-! Each Laurent coordinate chart detects the whole smoothing when the parameter is nonzero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open WP.AlgebraicGeometry.UniversalSmoothing.NodeLaurent
open LaurentPolynomial

variable {R : Type} [CommRing R] (d : R)

private theorem switch (b : Bool) (n : ℕ) :
    (laurentCoefficient R (-(n : ℤ))).comp (coordinateMap R d (!b)).toLinearMap =
      d ^ n • (laurentCoefficient R (n : ℤ)).comp (coordinateMap R d b).toLinearMap := by
  apply (nodeBasis R d).ext
  intro z
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
    smul_eq_mul]
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, z = (m : ℤ) ∨ z = -(m : ℤ) := ⟨z.natAbs, by omega⟩
  · rw [coordinateMap_basis_nat, coordinateMap_basis_nat]
    cases b
    · simp only [xValue, Bool.not_false, ↓reduceIte, Bool.false_eq_true, mul_pow,
        T_pow, Int.mul_neg, Int.mul_one]
      rw [← map_pow, ← single_eq_C_mul_T]
      simp only [laurentCoefficient, LinearMap.coe_mk, AddHom.coe_mk,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, T_apply, neg_inj]
      split
      · rename_i h
        rw [Int.ofNat_inj.mp h, mul_one]
      rw [mul_zero]
    · by_cases h : m = 0
      · subst m
        by_cases hn : n = 0
        · subst n
          simp [laurentCoefficient]
        simp [laurentCoefficient, ← T_zero, hn, eq_comm]
      have hne : (m : ℤ) ≠ -(n : ℤ) := by omega
      simp only [xValue, Bool.not_true, ↓reduceIte, Bool.false_eq_true, laurentCoefficient,
        LinearMap.coe_mk, AddHom.coe_mk, negative_power_coefficient R d n m (by omega), T_pow,
        Int.mul_one, T_apply, hne, mul_zero]
  · rw [coordinateMap_basis_neg_nat, coordinateMap_basis_neg_nat]
    cases b
    · by_cases h : m = 0
      · subst m
        by_cases hn : n = 0
        · subst n
          simp [laurentCoefficient]
        simp [laurentCoefficient, ← T_zero, hn, eq_comm]
      have hne : (m : ℤ) ≠ -(n : ℤ) := by omega
      simp only [yValue, Bool.not_false, ↓reduceIte, Bool.false_eq_true, laurentCoefficient,
        LinearMap.coe_mk, AddHom.coe_mk, negative_power_coefficient R d n m (by omega), T_pow,
        Int.mul_one, T_apply, hne, mul_zero]
    · simp only [yValue, Bool.not_true, ↓reduceIte, Bool.false_eq_true, mul_pow,
        T_pow, Int.mul_neg, Int.mul_one]
      rw [← map_pow, ← single_eq_C_mul_T]
      simp only [laurentCoefficient, LinearMap.coe_mk, AddHom.coe_mk,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, T_apply, neg_inj]
      split
      · rename_i h
        rw [Int.ofNat_inj.mp h, mul_one]
      rw [mul_zero]

theorem branch_injective [IsDomain R] (hd : d ≠ 0) (b : Bool) :
    Function.Injective (coordinateMap R d b) := by
  intro x y h
  have he : coordinateMap R d (!b) x = coordinateMap R d (!b) y := by
    apply LaurentPolynomial.ext
    intro z
    obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, z = (n : ℤ) ∨ z = -(n : ℤ) := ⟨z.natAbs, by omega⟩
    · have hs := switch d (!b) n
      rw [Bool.not_not] at hs
      apply mul_left_cancel₀ (pow_ne_zero n hd)
      have eq := congrArg (laurentCoefficient R (-(n : ℤ))) h
      exact (DFunLike.congr_fun hs x).symm.trans (eq.trans (DFunLike.congr_fun hs y))
    · have hs := switch d b n
      refine (DFunLike.congr_fun hs x).trans (Eq.trans ?_ (DFunLike.congr_fun hs y).symm)
      simp [h]
  apply coordinate_jointly_injective R d
  cases b
  · exact Prod.ext h he
  · exact Prod.ext he h


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
