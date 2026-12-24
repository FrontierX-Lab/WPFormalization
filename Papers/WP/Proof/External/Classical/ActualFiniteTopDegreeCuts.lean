import Papers.WP.Proof.External.Classical.ActualTopDegreeComparison

/-! Recover the cofinal test for a prescribed top pairing by a finite
comparison of geometric mixed degrees. -/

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

variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
  {I : A →ₗ[ℝ] ℝ} {x y : A} {r : ℝ} {d : ℕ}

/-- The scalar tables live on geometric test schemes. The target ring may
be unrelated to the ring used for geometric degree computations. -/
theorem Degrees.cofinal_cuts (D : Degrees q) (hy : D.ray 0)
    (hm : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ D.ray m)
    (hcmp : ∀ b c : ℕ, b + c = d → D.value (𝟙 W) b c = r * I (x ^ b * y ^ c))
    (hr : r ≠ 0) (hW : topologicalKrullDim W ≤ ↑d) :
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
      I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
        ScaledInterpolatingCartierSlice K
          (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k := by
  have hY : GeneratedRay D.pairing X₂ := by
    simpa only [Nat.cast_zero, zero_smul, zero_add] using hy.generated
  intro N
  obtain ⟨m, hn, hM⟩ := hm N
  refine ⟨m, hn, fun k hk hd hz => ?_⟩
  let F := D.pairing.integral (𝟙 W)
  have ht : ∀ b c : ℕ, b + c = d → F (X₁ ^ b * X₂ ^ c) = r * I (x ^ b * y ^ c) := by
    intro b c hbc
    exact (D.pairing_monomial (𝟙 W) b c).trans (hcmp b c hbc)
  let ν (i : ℕ) := F (((m : ℝ) • X₁ + X₂) ^ (d - i) * X₂ ^ i)
  have he (i : ℕ) (hi : i ≤ d) :
      ν i = r * I (((m : ℝ) • x + y) ^ (d - i) * y ^ i) := compare_row ht _ hi
  apply transfer_slice hr hd he
  have hnorm : D.pairing.integral (𝟙 W) = (1 : ℝ) • F := (one_smul ℝ F).symm
  have hne : ν k ≠ 0 := by rw [he k hd.le]; exact mul_ne_zero hr hz
  exact hM.generated.scaled_slice hY hnorm one_ne_zero hW hk hd hne

end Bivariate
end WP.NefFoundations
