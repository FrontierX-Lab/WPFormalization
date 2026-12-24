import Papers.WP.Proof.Spectral.Huang.Raw.CarrierRawLarge
import Papers.WP.Proof.Spectral.Huang.RawUpper.RawBinomialLower
import Papers.WP.Proof.Spectral.Huang.RawUpper.RawFinitePrefix

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP WP.External Real Finset

lemma retained_theta_mono (κ κ' : ℝ) (hκ : κ ≤ κ') (g n : ℕ) (hg : 0 < g)
    (Θ : ℝ) (h : Θ⁻¹ ≤ exp (-κ'*(n:ℝ)*((n:ℝ)+1)/(2*g))) :
    Θ⁻¹ ≤ exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) := by
  refine h.trans (exp_le_exp.mpr ?_)
  have hgp : 0 < (g:ℝ) := by exact_mod_cast hg
  have hp : 0 ≤ (n:ℝ)*((n:ℝ)+1)/(2*g) := by positivity
  have hh := neg_le_neg (mul_le_mul_of_nonneg_right hκ hp)
  convert hh using 1 <;> ring

/-- The entire original raw carrier theorem type. All actual near/deep
estimates, finite closed prefixes, binomial and log clauses are proved. -/
theorem huang_raw_tail_bounds_proved {P : PsiTheory} (G : WeilPeterssonGeometry P) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℕ, 4 ≤ C ∧
      ∀ (g n h₀ a₀ k R J : ℕ) (Θ : ℝ), 3 ≤ g → 1 ≤ k →
        3 ≤ 2*h₀+a₀+k → RawTailDomain g n (carrierComplexity h₀ a₀ k) R J →
        1 ≤ Θ → Θ⁻¹ ≤ exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
        let t := carrierOrder h₀ a₀ k R
        let N := ambientFactorialIndex g n
        (exp ((N:ℝ)*log (64*(n+1:ℝ))/(128*(n+1:ℝ))) ≤ (Nat.choose N J:ℝ)) ∧
        ∀ p : CarrierPattern k,
          patternNearTail G p g n h₀ a₀ R J ≤
            Θ*((C*t:ℕ):ℝ)^(8*t)/(g:ℝ)^(R+1)*(n+1:ℝ)^(R+2) ∧
          patternDeepTail G p g n h₀ a₀ R J ≤
            Θ*((C*t:ℕ):ℝ)^(3*t)*(p.blocks.card+1:ℝ)^n*(N+1:ℝ)^(2*p.blocks.card)/
              (Nat.choose N J:ℝ) ∧
          (R+1:ℝ)*log g+(n:ℝ)*log (p.blocks.card+1:ℝ)+
            2*(p.blocks.card:ℝ)*log (N+1:ℝ) ≤ criticalDeepExponent g (n+1) t := by
  obtain ⟨κn,hκn,Cn,hCn,Gn,hGn,hn⟩ := pattern_near_raw_large_genus P G
  obtain ⟨κd,hκd,Cd,hCd,Gd,hGd,hd⟩ := pattern_deep_raw_large_genus P G
  let G₀ := max Gn Gd
  obtain ⟨Cf,hCf,hfinite⟩ := RawUpper.pattern_raw_upper_finite_prefix G G₀
  let C := max Cf (max Cn Cd)
  let κ := max κn κd
  have hC : 4 ≤ C := hCf.trans (le_max_left _ _)
  have hCnC : Cn ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCdC : Cd ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCfC : Cf ≤ C := le_max_left _ _
  refine ⟨κ,lt_of_lt_of_le hκn (le_max_left _ _),C,hC,?_⟩
  intro g n h₀ a₀ k R J Θ hg _hk hst hdom hΘ hΘinv
  refine ⟨RawUpper.raw_binomial_lower g n _ R J hdom,?_⟩
  intro p
  have hcost := RawUpper.raw_pattern_log_cost g n h₀ a₀ k R J hg hst hdom p
  refine ⟨?_,?_,hcost⟩
  · by_cases hlarge : G₀ ≤ g
    · have hΘn := retained_theta_mono κn κ (le_max_left _ _) g n (by omega) Θ hΘinv
      have hh := hn g (by dsimp [G₀] at hlarge; omega) n h₀ a₀ k R J hst hdom p Θ hΘ hΘn
      exact hh.trans (by gcongr)
    · have hh := (hfinite g n h₀ a₀ k R J Θ hg (by omega) hst hdom hΘ p).1
      exact hh.trans (by gcongr)
  · by_cases hlarge : G₀ ≤ g
    · have hΘd := retained_theta_mono κd κ (le_max_right _ _) g n (by omega) Θ hΘinv
      have hh := hd g (by dsimp [G₀] at hlarge; omega) n h₀ a₀ k R J hst hdom p Θ hΘ hΘd
      exact hh.trans (by gcongr)
    · have hh := (hfinite g n h₀ a₀ k R J Θ hg (by omega) hst hdom hΘ p).2
      exact hh.trans (by gcongr)

end WP.V5.Spectral.RawFollowup
