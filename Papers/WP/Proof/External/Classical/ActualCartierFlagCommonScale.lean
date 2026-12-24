import Papers.WP.Proof.External.Classical.ActualPointDegreeByCartierRestriction

/-! A common scalar for all three adjacent terms follows from the original
ambient normalization and a common positive power of the two lines. -/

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

variable {T : Scheme.{0}} {J : CartierPairing A q} {L M : W.Modules}
    {x y : A} {s r : ℝ} {I : A →ₗ[ℝ] ℝ} {t : T ⟶ W} {k d : ℕ}

private theorem scaled_product (u v : ℕ) :
    (s • x) ^ u * (s • y) ^ v = (s ^ (u + v)) • (x ^ u * y ^ v) := by
  rw [smul_pow, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]

/-- The codimension of the flag and the remaining two exponents give the
same power of the scaling factor in every complementary degree. -/
theorem TwoLineFlag.scaled (h : TwoLineFlag L M (d - (k + 1)) (k - 1) t)
    (hx : J.represents L (s • x)) (hy : J.represents M (s • y))
    (hr : J.integral (𝟙 W) = r • I) (hk : 1 ≤ k) (hd : k < d)
    (u v : ℕ) (huv : u + v = 2) :
    J.integral t ((s • x) ^ u * (s • y) ^ v) =
      (s ^ d * r) * I (x ^ (d - (k - 1 + v)) * y ^ (k - 1 + v)) := by
  rw [h.integral hx hy, hr]
  have hprod : ∀ a b : A, a ^ (d - (k + 1)) * b ^ (k - 1) * (a ^ u * b ^ v) =
      a ^ (d - (k - 1 + v)) * b ^ (k - 1 + v) := by
    intro a b
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    rw [show d - (k + 1) + u = d - (k - 1 + v) by omega]
  rw [hprod, scaled_product, show d - (k - 1 + v) + (k - 1 + v) = d by omega,
    map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem TwoLineFlag.common_scale (h : TwoLineFlag L M (d - (k + 1)) (k - 1) t)
    (hx : J.represents L (s • x)) (hy : J.represents M (s • y))
    (hr : J.integral (𝟙 W) = r • I) (hk : 1 ≤ k) (hd : k < d) :
    let μ := fun j => I (x ^ (d - j) * y ^ j)
    J.integral t ((s • x) * (s • x)) = (s ^ d * r) * μ (k - 1) ∧
    J.integral t ((s • x) * (s • y)) = (s ^ d * r) * μ k ∧
    J.integral t ((s • y) * (s • y)) = (s ^ d * r) * μ (k + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_zero, mul_one, sq, Nat.add_zero] using
      h.scaled hx hy hr hk hd 2 0 rfl
  · simpa only [pow_one, Nat.sub_add_cancel hk] using h.scaled hx hy hr hk hd 1 1 rfl
  · simpa only [pow_zero, one_mul, sq, show k - 1 + 2 = k + 1 by omega] using
      h.scaled hx hy hr hk hd 0 2 rfl

end WP.NefFoundations
