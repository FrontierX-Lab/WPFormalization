import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingWeight
import Papers.WP.Proof.Spectral.Huang.Raw.SeparatingScalar

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP WP.External Finset

lemma separating_gamma_binomial {g n : ℕ} (q : SeparatingAllocation g n) (hg : 2 ≤ g) :
    (Real.Gamma (leftComplexity q:ℝ)*Real.Gamma (rightComplexity q:ℝ))/
      Real.Gamma (complexity g n) =
        1/(separatingDeficit q:ℝ)/(Nat.choose (ambientFactorialIndex g n) (separatingDeficit q):ℝ) := by
  have hN : leftComplexity q+rightComplexity q-1 = ambientFactorialIndex g n := by
    have h := separating_complexity_budget q
    unfold complexity at h
    unfold ambientFactorialIndex
    omega
  calc
    _ = (((leftComplexity q-1).factorial:ℝ)*((rightComplexity q-1).factorial:ℝ))/
        ((leftComplexity q+rightComplexity q-1).factorial:ℝ) := by
      rw [gamma_nat_factorial _ (left_complexity_pos q),gamma_nat_factorial _ (right_complexity_pos q),
        gamma_nat_factorial (complexity g n) (by unfold complexity; omega),←separating_complexity_budget q]
    _ = _ := by
      rw [separating_factorial_binomial _ _ (left_complexity_pos q) (right_complexity_pos q),
        ←separating_deficit_eq q,hN]

theorem separating_weight_binomial (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 1 ≤ B ∧ 0 < κ ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ n : ℕ, ∀ q : SeparatingAllocation g n,
      ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      separatingWeight G q 0 ≤ B*Θ*(Nat.choose n q.val.2:ℝ)/
        (separatingDeficit q:ℝ)/(Nat.choose (ambientFactorialIndex g n) (separatingDeficit q):ℝ) := by
  obtain ⟨B,κ,hB,hκ,g₀,hg₀,h⟩ := separating_gamma_weight_bound P G
  refine ⟨B^3,κ,one_le_pow₀ (by linarith),hκ,g₀,hg₀,?_⟩
  intro g hg n q Θ hΘ hΘinv
  have hh := h g hg n q Θ hΘ hΘinv
  have hγ := separating_gamma_binomial q (hg₀.trans hg)
  calc
    _ ≤ _ := hh
    _ = (B^3*Θ*(Nat.choose n q.val.2:ℝ))*
        ((Real.Gamma (leftComplexity q:ℝ)*Real.Gamma (rightComplexity q:ℝ))/
          Real.Gamma (complexity g n)) := by ring
    _ = _ := by rw [hγ]; ring

lemma separating_choose_near {g n : ℕ} (q : SeparatingAllocation g n) :
    (Nat.choose n q.val.2:ℝ) ≤ (n+1:ℝ)^(separatingDeficit q+1) := by
  have ha : (q.val.2:ℕ) ≤ n := Nat.le_of_lt_succ q.val.2.isLt
  by_cases h : leftComplexity q ≤ rightComplexity q
  · have hi := (separating_min_cusp_bound q).1 h
    have hp : (Nat.choose n q.val.2:ℝ) ≤ (n:ℝ)^(q.val.2:ℕ) := by
      exact_mod_cast Nat.choose_le_pow n q.val.2
    exact hp.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _).trans
      (pow_le_pow_right₀ (by norm_num) hi))
  · have hi := (separating_min_cusp_bound q).2 (le_of_not_ge h)
    have hp : (Nat.choose n (n-q.val.2):ℝ) ≤ (n:ℝ)^(n-q.val.2) := by
      exact_mod_cast Nat.choose_le_pow n (n-q.val.2)
    rw [Nat.choose_symm ha] at hp
    exact hp.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _).trans
      (pow_le_pow_right₀ (by norm_num) hi))

lemma separating_deep_choose {g n J : ℕ} (q : SeparatingAllocation g n)
    (hJ : J < separatingDeficit q) :
    Nat.choose (ambientFactorialIndex g n) J ≤
      Nat.choose (ambientFactorialIndex g n) (separatingDeficit q) := by
  have hd := separating_deficit_le_half q
  exact choose_le_of_between _ _ _ (by omega) (by omega)

end WP.V5.Spectral.RawFollowup
