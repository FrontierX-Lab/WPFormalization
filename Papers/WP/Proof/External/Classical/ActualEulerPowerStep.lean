import Papers.WP.Proof.External.Classical.ActualEulerDifferenceSums

/-! Compute one finite difference of an intersection power. -/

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


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

variable (I : A →ₗ[ℝ] ℝ) (z x y : A)

def powerTable (d b c : ℕ) : ℝ := I ((z - b • x - c • y) ^ d)

def coefficient (w : A) (d i : ℕ) : A →ₗ[ℝ] ℝ :=
  I.comp (LinearMap.mulRight ℝ (w ^ (d - i) * (d.choose i : A)))

theorem power_drop (w : A) (d : ℕ) :
    I ((z + w) ^ d) - I (z ^ d) = ∑ i ∈ Finset.range d, coefficient I w d i (z ^ i) := by
  rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
    mul_one, mul_one, map_add, add_sub_cancel_right, map_sum]
  simp only [coefficient, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc]

theorem power_stepX (d : ℕ) :
    stepX (powerTable I z x y d) =
      ∑ i ∈ Finset.range d, powerTable (coefficient I x d i) (z - x) x y i := by
  funext b c
  simp only [stepX, powerTable, Finset.sum_apply, add_smul, one_smul]
  rw [show z - (b • x + x) - c • y = z - x - b • x - c • y by abel]
  exact (congrArg (fun a : A => I (a ^ d) - I ((z - x - b • x - c • y) ^ d))
    (show z - b • x - c • y = z - x - b • x - c • y + x by abel)).trans (power_drop I _ x d)

theorem power_stepY (d : ℕ) :
    stepY (powerTable I z x y d) =
      ∑ i ∈ Finset.range d, powerTable (coefficient I y d i) (z - y) x y i := by
  funext b c
  simp only [stepY, powerTable, Finset.sum_apply, add_smul, one_smul]
  rw [show z - b • x - (c • y + y) = z - y - b • x - c • y by abel]
  exact (congrArg (fun a : A => I (a ^ d) - I ((z - y - b • x - c • y) ^ d))
    (show z - b • x - c • y = z - y - b • x - c • y + y by abel)).trans (power_drop I _ y d)

theorem coefficient_top (w t : A) (d : ℕ) :
    coefficient I w (d + 1) d t = ((d + 1 : ℕ) : ℝ) * I (t * w) := by
  rw [coefficient, LinearMap.comp_apply, LinearMap.mulRight_apply,
    Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right, ← mul_assoc,
    ← smul_eq_mul ((d + 1 : ℕ) : ℝ), ← map_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm]

end Bivariate
end WP.NefFoundations
