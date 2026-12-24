import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNodeCoordinates

/-! Clearing a scalar denominator on one branch and descending it using both branches. -/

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

theorem clear_branch [IsDomain R] (hd : d ≠ 0) (f : LaurentPolynomial R) :
    ∃ (r : R) (z : NodeRing R d), r ≠ 0 ∧ coordinateMap R d false z = r • f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨r, x, hr, hx⟩ := hf
    obtain ⟨s, y, hs, hy⟩ := hg
    refine ⟨r * s, s • x + r • y, mul_ne_zero hr hs, ?_⟩
    rw [map_add, map_smul, map_smul, hx, hy, smul_smul, smul_smul, mul_comm s r, smul_add]
  | C_mul_T i a =>
    obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, i = (n : ℤ) ∨ i = -(n : ℤ) := ⟨i.natAbs, by omega⟩
    · refine ⟨1, a • nodeBasis R d (n : ℤ), one_ne_zero, ?_⟩
      rw [map_smul, coordinateMap_basis_nat, one_smul, Algebra.smul_def]
      simp only [xValue, Bool.false_eq_true, ↓reduceIte, T_pow, Int.mul_one]
      rfl
    · refine ⟨d ^ n, a • nodeBasis R d (-(n : ℤ)), pow_ne_zero n hd, ?_⟩
      rw [map_smul, coordinateMap_basis_neg_nat, Algebra.smul_def, Algebra.smul_def]
      simp only [yValue, Bool.false_eq_true, ↓reduceIte, mul_pow, T_pow, Int.mul_neg, Int.mul_one]
      rw [← map_pow, mul_left_comm]
      rfl

theorem descend_scalar (x : NodeRing R d) (r : R)
    (h : ∀ b, ∃ f : LaurentPolynomial R, coordinateMap R d b x = r • f) :
    ∃ z : NodeRing R d, x = r • z := by
  let u := nodeBasis R d
  have ht (i : ℤ) : ∃ a : R, u.repr x i = r * a := by
    obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, i = (n : ℤ) ∨ i = -(n : ℤ) := ⟨i.natAbs, by omega⟩
    · obtain ⟨f, hf⟩ := h false
      refine ⟨laurentCoefficient R (n : ℤ) f, ?_⟩
      change (nodeBasis R d).coord (n : ℤ) x = _
      rw [← positive_coefficient_map, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hf,
        map_smul, smul_eq_mul]
    · obtain ⟨f, hf⟩ := h true
      refine ⟨laurentCoefficient R (n : ℤ) f, ?_⟩
      change (nodeBasis R d).coord (-(n : ℤ)) x = _
      rw [← negative_coefficient_map, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hf,
        map_smul, smul_eq_mul]
  choose a ha using ht
  refine ⟨∑ i ∈ (u.repr x).support, a i • u i, ?_⟩
  rw [Finset.smul_sum]
  conv_lhs => rw [← u.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha, mul_smul]


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
