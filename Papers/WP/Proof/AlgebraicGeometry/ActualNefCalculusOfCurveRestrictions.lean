import Papers.WP.Proof.External.NefIntersection
import Papers.WP.Proof.Geometry.NefAlgebraicIntersectionLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualSurfaceMixedDegreeFromRestrictions

/-! Algebraic surface cuts suffice along one sequence of rational
perturbations. There is no norm or continuity assumption on the class ring. -/

noncomputable section
set_option autoImplicit false

open Filter WP.External
open scoped Topology

namespace WP.NefFoundations

/-- Construct the nef calculus from the first differences of the Euler
characteristic on mixed surface cuts. The clearing factor s may depend on
the cut and perturbation. Only one ray on each surface needs an upper bound. -/
def actualNefCalculusOfCurveRestrictions {g n : ℕ} (D : DMClasses g n)
    (nef : D.Carrier → Prop) (H : D.Carrier)
    (cuts : ∀ x y, nef x → nef y → ∀ k : ℕ, 1 ≤ k → k < WP.dimension g n →
      ∀ m : ℕ,
      let t := (1 : ℝ) / (m + 1)
      let M := fun j : ℕ =>
        D.integral ((x + t • H) ^ (WP.dimension g n - j) * (y + t • H) ^ j)
      ∃ (s : ℝ) (a b : ℕ) (c u v K : ℝ) (χ : ℕ → ℕ → ℝ),
        0 < s ∧ 0 < a ∧ 0 ≤ K ∧
        (a : ℝ) = s * M (k - 1) ∧ (b : ℝ) = s * M k ∧ c = s * M (k + 1) ∧
        (∀ i j : ℕ, χ (i + 1) j = χ i j + u + (a : ℝ) * i - (b : ℝ) * j) ∧
        (∀ i j : ℕ, χ i (j + 1) = χ i j + v - (b : ℝ) * i + c * j) ∧
        ∀ l : ℕ, χ (b * l) (a * l) ≤ K * (l + 1)) :
    NefIntersectionCalculus D where
  Nef := nef
  teissier x y hx hy k hk hdim := by
    let M (j : ℕ) (t : ℝ) :=
      D.integral ((x + t • H) ^ (WP.dimension g n - j) * (y + t • H) ^ j)
    let t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hM (j : ℕ) : Tendsto (fun m => M j (t m)) atTop (𝓝 (M j 0)) :=
      (continuous_integral_mixed_algebraPerturbation D.integral x y H
        (WP.dimension g n - j) j).continuousAt.tendsto.comp ht
    have bound (m : ℕ) : M (k - 1) (t m) * M (k + 1) (t m) ≤ M k (t m) ^ 2 := by
      obtain ⟨s, a, b, c, u, v, K, χ, hs, ha, hK, h₁, h₂, h₃, hX, hY, hg⟩ :=
        cuts x y hx hy k hk hdim m
      have hd := actualSurfaceMixedDegree_from_restrictions χ u v K a b c ha hK hX hY hg
      rw [h₁, h₂, h₃, mul_mul_mul_comm, ← sq, mul_pow] at hd
      exact le_of_mul_le_mul_left hd (pow_pos hs 2)
    have h := le_of_tendsto_of_tendsto ((hM (k - 1)).mul (hM (k + 1))) ((hM k).pow 2)
      (Eventually.of_forall bound)
    simpa only [M, zero_smul, add_zero] using h

end WP.NefFoundations
