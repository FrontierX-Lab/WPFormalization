import Papers.WP.Proof.External.Classical.ActualSampledRayDegree

/-! Coefficients of the ordinary polynomial of a pencil determine the
mixed moments even for class algebras with zero divisors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


open Filter
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

open Polynomial

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

def momentPolynomial (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((d.choose j : ℝ) * I (x ^ j * y ^ (d - j))) * Polynomial.X ^ j

theorem moment_at (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) (r : ℝ) :
    (momentPolynomial I x y d).eval r = I ((r • x + y) ^ d) := by
  rw [momentPolynomial, eval_finsetSum, add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul, eval_C, eval_pow, eval_X, _root_.smul_pow, smul_mul_assoc,
    ← nsmul_eq_mul', map_nsmul, map_smul, smul_eq_mul, nsmul_eq_mul]
  ring

theorem moment_degree (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) :
    (momentPolynomial I x y d).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem moment_coefficient (I : A →ₗ[ℝ] ℝ) (x y : A) {d i : ℕ} (hi : i ≤ d) :
    (momentPolynomial I x y d).coeff i =
      (d.choose i : ℝ) * I (x ^ i * y ^ (d - i)) := by
  rw [momentPolynomial, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
    ite_eq_left (Nat.lt_succ_of_le hi)]

theorem moment_interpolate {I : A →ₗ[ℝ] ℝ} {J : B →ₗ[ℝ] ℝ} {x y : A} {z w : B}
    {d : ℕ} {r : Fin (d + 1) → ℝ} (hr : Function.Injective r)
    (h : ∀ i, I ((r i • x + y) ^ d) = J ((r i • z + w) ^ d)) (i : ℕ) (hi : i ≤ d) :
    I (x ^ i * y ^ (d - i)) = J (z ^ i * w ^ (d - i)) := by
  have e : momentPolynomial I x y d = momentPolynomial J z w d := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ hr (fun j => ?_) ?_
    · rw [moment_at, moment_at, h]
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le (moment_degree I x y d) (moment_degree J z w d))
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.choose_pos hi).ne')
  rw [← moment_coefficient I x y hi, ← moment_coefficient J z w hi, e]


end GradedSections
end WP.NefFoundations
