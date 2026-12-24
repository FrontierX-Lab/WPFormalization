import Papers.WP.Proof.External.NefIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualNefMixedDegreesOnClosure
import Papers.WP.Proof.AlgebraicGeometry.ActualSurfaceMixedDegreeFromRestrictions

/-! The one-point nef interface with nef classes defined as limits of ample
divisors. Surface cuts are needed on the rational ample locus only. -/

noncomputable section
set_option autoImplicit false

open WP.External

namespace WP.NefFoundations

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pass from surface restrictions for a dense set of ample divisors to the
one-point nef realization on the given intersection algebra. All three
surface degrees use the same clearing factor for each pair and cut. -/
theorem actualOnePointNefOfSurfaceCuts {P : WP.PsiTheory} (I : IntersectionRealization.{0} P)
    (g : ℕ) (f : V →ₗ[ℝ] (I.classes g 1).Carrier) (S : Set V)
    (hψ : (I.classes g 1).psi 0 ∈ f '' closure S)
    (hκ : (I.classes g 1).kappa₁ ∈ f '' closure S)
    (cuts : ∀ x ∈ S, ∀ y ∈ S, ∀ k : ℕ, 1 ≤ k → k < WP.dimension g 1 →
      let M := fun j : ℕ =>
        (I.classes g 1).integral (f x ^ (WP.dimension g 1 - j) * f y ^ j)
      ∃ (s : ℝ) (a b : ℕ) (c u v K : ℝ) (χ : ℕ → ℕ → ℝ),
        0 < s ∧ 0 < a ∧ 0 ≤ K ∧
        (a : ℝ) = s * M (k - 1) ∧ (b : ℝ) = s * M k ∧ c = s * M (k + 1) ∧
        (∀ i j : ℕ, χ (i + 1) j = χ i j + u + (a : ℝ) * i - (b : ℝ) * j) ∧
        (∀ i j : ℕ, χ i (j + 1) = χ i j + v - (b : ℝ) * i + c * j) ∧
        ∀ l : ℕ, χ (b * l) (a * l) ≤ K * (l + 1)) :
    Nonempty (OnePointNefRealization.{0} P g) := by
  refine ⟨⟨I, ⟨fun z => z ∈ f '' closure S, ?_⟩, hψ, hκ⟩⟩
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ k hk hdim
  refine actualNefMixedDegrees_on_closure f (I.classes g 1).integral S
    (WP.dimension g 1) k ?_ hx hy
  intro x hx y hy
  obtain ⟨s, a, b, c, u, v, K, χ, hs, ha, hK, h₁, h₂, h₃, hX, hY, hg⟩ :=
    cuts x hx y hy k hk hdim
  have hd := actualSurfaceMixedDegree_from_restrictions χ u v K a b c ha hK hX hY hg
  rw [h₁, h₂, h₃, mul_mul_mul_comm, ← sq, mul_pow] at hd
  exact le_of_mul_le_mul_left hd (pow_pos hs 2)

end WP.NefFoundations
