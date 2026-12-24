import Papers.WP.Proof.HigherOrder.V5ExponentialSeparating

/-! The full separating update uses only strictly lower normalized coefficients. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_separating_lower_order_step {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ∀ (σ₀ M a T : ℝ) (N t : ℕ) (d : List ℕ), 0 ≤ σ₀ → 0 < M → 0 < a → a ≤ M →
      σ₀ + a ≤ σ₁ → 1 ≤ N → 1 ≤ T →
      ∀ (F : ComplexCanonical.HierarchyJet) (e c g : WP.HigherOrder.Series),
      (∀ i, 0 ≤ PowerSeries.coeff i e) → (∀ i, 0 ≤ PowerSeries.coeff i c) → (∀ i, 0 ≤ PowerSeries.coeff i g) →
      (∀ q, PowerSeries.constantCoeff (F.cusp q) = 1) → (∀ q, PowerSeries.constantCoeff (F.genus q) = 1) →
      (∀ i : ℕ, i ≤ N - 1 → ∀ v : List ℕ, ‖PowerSeries.coeff i (F.profile v)‖ ≤
        exponentialOrderScale M a v.length i ^ i * PowerSeries.coeff i e * Real.exp ((σ₀ + a) * v.sum)) →
      (∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q → ‖PowerSeries.coeff i (F.cusp q)‖ ≤
        exponentialOrderScale M a q i ^ i * PowerSeries.coeff i c) →
      (∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q → ‖PowerSeries.coeff i (F.genus q)‖ ≤
        exponentialOrderScale M a q i ^ i * PowerSeries.coeff i g) →
      (∀ v : ℕ, ∀ b : List ℕ, Stable v b.length → ‖ComplexCanonical.smallW P R z v b‖ ≤
        Real.Gamma (complexity v b.length : ℝ) * T ^ complexity v b.length) →
      ‖PowerSeries.coeff N (ComplexCanonical.separatingSeries P R z F N t d)‖ ≤
        C₀ * exponentialOrderScale M a (t :: d).length N ^ N * PowerSeries.coeff N
          (exponentialSeparatingMajorant N (3 * T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1) e c g) *
            Real.exp ((σ₀ + a) * (t :: d).sum) := by
  obtain ⟨C₀, hC₀, hsep⟩ := actual_separatingSeries_exponential_majorant hρ hgap hK
  refine ⟨C₀, hC₀, ?_⟩
  intro P R z hw σ₀ M a T N t d hσ₀ hM ha haM hσ₁ hN hT F e c g he hc hg hc0 hg0 hprofile hcusp hgenus hsmall
  let p := (t :: d).length
  let Z := exponentialOrderScale M a p N
  have hCountZ : ((d.length + 1 + N : ℕ) : ℝ) ≤ Z := by
    have hNscale : (N : ℝ) ≤ M * N / a := by
      simpa only [exponentialOrderScale, Nat.cast_zero, zero_add] using
        (order_le_exponentialOrderScale (p := 0) (j := N) ha haM)
    dsimp [Z, exponentialOrderScale, p]
    push_cast
    linarith
  have hscalar (f : ℕ → PowerSeries ℂ) (C : WP.HigherOrder.Series) (hC : ∀ i, 0 ≤ PowerSeries.coeff i C)
      (hOld : ∀ i : ℕ, i ≤ N - 1 → ∀ q : ℕ, 1 ≤ q → ‖PowerSeries.coeff i (f q)‖ ≤
        exponentialOrderScale M a q i ^ i * PowerSeries.coeff i C)
      (loss q i : ℕ) (hloss : 1 ≤ loss) (_hlN : loss ≤ N) (hq : 1 ≤ q)
      (hqp : q ≤ d.length + 1 + loss) (hi : i + loss ≤ N) :
      ‖PowerSeries.coeff i (f q)‖ ≤ Z ^ i * PowerSeries.coeff i C := by
    have hscale : exponentialOrderScale M a q i ≤ Z := shifted_marking_order_scale_le ha haM
      (by simpa only [p, List.length_cons] using hqp) (by omega)
    exact (hOld i (by omega) q hq).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM.le ha _ _) hscale i) (hC i))
  have hprof (i : ℕ) (hi : i ≤ N - 1) (v : List ℕ) (_hv : 1 ≤ v.length) (hvp : v.length ≤ d.length + 1) :
      ‖PowerSeries.coeff i (F.profile v)‖ ≤ Z ^ i * PowerSeries.coeff i e * Real.exp ((σ₀ + a) * v.sum) := by
    have hscale : exponentialOrderScale M a v.length i ≤ Z := shifted_marking_order_scale_le ha haM
      (r := 0) (by simpa only [p, List.length_cons, Nat.add_zero] using hvp) (by omega)
    exact (hprofile i hi v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exponentialOrderScale_nonneg hM.le ha _ _) hscale i) (he i))
        (Real.exp_pos _).le)
  exact hsep P R z hw (σ₀ + a) Z T N t d (by linarith) hσ₁ hCountZ hT F e c g he hc hg hc0 hg0
    (hscalar F.cusp c hc hcusp) (hscalar F.genus g hg hgenus) hprof hsmall

#print axioms actual_separating_lower_order_step

end WP.HigherOrder.V5
