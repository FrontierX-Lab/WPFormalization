import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.MomentCoefficientCuspGrowth

/-! Interpolation at odd cusp counts for the reciprocal-genus estimate. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CoefficientComposite
open Polynomial Finset

/-- The interpolation budget at an enlarged degree controls the mesh that
allows for every odd cusp count through 2i+1. -/
theorem odd_sample_genus (c Q i : ℕ) :
    momentSampleGenus c Q (2 * i) ≤ momentSampleGenus c (4 * (Q + i)) i := by
  simp only [momentSampleGenus]
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  rw [Nat.mul_assoc, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith

/-- Sample at 1, 3, …, 2i+1. The affine substitution sends the target n≥1
to (n+1)/2. One extra exponent absorbs the Q² loss for unlabelled cusps. -/
theorem coefficient_from_odd_moment_nodes (c C₀ Q i n : ℕ)
    (hc : 2 ≤ c) (hC₀ : 32 * c ≤ C₀) (hQ : 1 ≤ Q) (hi : 2 ≤ i) (hn : 1 ≤ n)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hScale : 2 * (M + 1) ≤ C₀)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ i)
    (hNodes : ∀ r : ℕ, Odd r → r ≤ 2 * i + 1 → |p.eval (r : ℝ)| ≤
      (2 * (momentSampleGenus c Q (2 * i) : ℝ) * ((Q + 2 * i : ℕ) : ℝ) ^ 2) ^ i *
        (2 * ((M + 1) * ((Q : ℝ)^2 * N)))) :
    |p.eval (n : ℝ)| ≤
      (n + 1 : ℝ) ^ i * (((5 * C₀ * (Q + i) : ℕ) : ℝ) ^ ((2 * c + 9) * i)) * N := by
  let J := 4 * (Q + i)
  let q := p.comp (C 2 * X - 1)
  have hq : q.natDegree ≤ i := by
    rw [show q = p.comp (C 2 * X - 1) from rfl, natDegree_comp]
    have hlin : (C 2 * X - 1 : Polynomial ℝ).natDegree ≤ 1 := by
      exact (natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul hp hlin).trans (by simp)
  have hdom : ((n : ℝ) + 1) / 2 ≤ n := by linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]
  have hg := coefficient_cusp_growth_from_moment_nodes_at c C₀ J i n
    (((n : ℝ) + 1) / 2) (by positivity) hdom hc hC₀ (by unfold J; omega) hi M
    ((Q : ℝ)^2 * N) hM (by positivity) hScale q hq (by
      intro k hk
      have hk₁ := (mem_Icc.mp hk).1
      have hk₂ := (mem_Icc.mp hk).2
      let r := 2 * (k - 1) + 1
      have he : ((r : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        dsimp [r]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk₁]
        push_cast
        ring
      simp only [q, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one, ← he]
      apply (hNodes r ⟨k-1, rfl⟩ (by unfold r; omega)).trans
      have hb : ((Q + 2 * i : ℕ) : ℝ) ≤ (J + i : ℝ) := by
        exact_mod_cast (show Q + 2 * i ≤ J + i by unfold J; omega)
      have hK := odd_sample_genus c Q i
      change _ ≤ momentSampleGenus c J i at hK
      gcongr)
  simp only [q, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    show 2 * (((n : ℝ) + 1) / 2) - 1 = (n : ℝ) by ring] at hg
  have hb : C₀ * (J + i) ≤ 5 * C₀ * (Q + i) := by unfold J; nlinarith
  have hQb : Q ≤ 5 * C₀ * (Q + i) := by
    exact (show Q ≤ Q + i by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have ht : 1 ≤ ((5 * C₀ * (Q + i) : ℕ) : ℝ) := by exact_mod_cast hQ.trans hQb
  refine hg.trans ?_
  rw [show (2 * c + 9) * i = (2 * c + 8) * i + i by ring, pow_add]
  rw [← mul_assoc _ _ N, mul_assoc _ _ ((Q : ℝ)^2)]
  gcongr
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hQb) 2).trans
    (pow_le_pow_right₀ ht hi)

end WP.V5.Spectral.CoefficientComposite
