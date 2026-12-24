import Papers.WP.Proof.External.Classical.ActualBivariateRestriction

/-! Compare two degree models by the top homogeneous part only. -/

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

variable {B : Type} [CommRing B] [Algebra ℝ B]

private theorem mixed_succ (I : A →ₗ[ℝ] ℝ) (x y : A) (m : ℝ) (a b c : ℕ) :
    I ((m • x + y) ^ (a + 1) * x ^ b * y ^ c) =
      m * I ((m • x + y) ^ a * x ^ (b + 1) * y ^ c) +
        I ((m • x + y) ^ a * x ^ b * y ^ (c + 1)) := by
  rw [← smul_eq_mul m, ← map_smul, ← map_add]
  congr 1
  simp only [Algebra.smul_def]
  ring

theorem compare_degree {I : A →ₗ[ℝ] ℝ} {F : B →ₗ[ℝ] ℝ} {x y : A} {u v : B}
    {d : ℕ} {r : ℝ}
    (h : ∀ b c : ℕ, b + c = d → F (u ^ b * v ^ c) = r * I (x ^ b * y ^ c))
    (m : ℝ) (a b c : ℕ) (hd : a + b + c = d) :
    F ((m • u + v) ^ a * u ^ b * v ^ c) =
      r * I ((m • x + y) ^ a * x ^ b * y ^ c) := by
  induction a generalizing b c with
  | zero => simpa using h b c (by omega)
  | succ a ih =>
    rw [mixed_succ, mixed_succ, ih (b + 1) c (by omega), ih b (c + 1) (by omega)]
    ring

/-- Only d+1 scalar equalities are necessary for the rows in degree d. -/
theorem compare_row {I : A →ₗ[ℝ] ℝ} {F : B →ₗ[ℝ] ℝ} {x y : A} {u v : B}
    {d : ℕ} {r : ℝ}
    (h : ∀ b c : ℕ, b + c = d → F (u ^ b * v ^ c) = r * I (x ^ b * y ^ c))
    (m : ℝ) {i : ℕ} (hi : i ≤ d) :
    F ((m • u + v) ^ (d - i) * v ^ i) =
      r * I ((m • x + y) ^ (d - i) * y ^ i) := by
  simpa only [pow_zero, mul_one] using compare_degree h m (d - i) 0 i (by omega)

/-- Transfer all three neighboring numbers through a common nonzero scalar. -/
theorem transfer_slice {μ ν : ℕ → ℝ} {k d : ℕ} {r : ℝ} (hr : r ≠ 0)
    (hd : k < d) (h : ∀ i, i ≤ d → ν i = r * μ i)
    (c : ScaledInterpolatingCartierSlice K ν k) :
    ScaledInterpolatingCartierSlice K μ k := by
  obtain ⟨T, q, hq, X, Y, Z, s, hs, h₁, h₂, h₃, hc⟩ := c
  rw [h (k - 1) (by omega), ← mul_assoc] at h₁
  rw [h k (by omega), ← mul_assoc] at h₂
  rw [h (k + 1) (by omega), ← mul_assoc] at h₃
  exact ⟨T, q, hq, X, Y, Z, s * r, mul_ne_zero hs hr, h₁, h₂, h₃, hc⟩

end Bivariate
end WP.NefFoundations
