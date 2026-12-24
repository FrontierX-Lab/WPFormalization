import Papers.WP.Proof.Spectral.Huang.Envelope.AllGenusEnvelope
import Papers.WP.Proof.Critical.CutVolumeRatio
import Papers.WP.Proof.Volumes.CriticalVolumeUpperProved

/-! An all-genus retained-Theta product bound on the actual WP volumes.
The complexity budget is ordinary Euler bookkeeping, not a tail estimate. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.AllGenusWeightProof
open WP WP.External Finset

theorem actual_product_gamma_ratio_retained (P : PsiTheory)
    (G : WeilPeterssonGeometry P) :
    ∃ U β κ : ℝ, 0 < U ∧ 0 < β ∧ 0 < κ ∧
      ∀ g : ℕ, 2 ≤ g → ∀ n Q : ℕ, 1 ≤ Q → ∀ a b : Fin Q → ℕ,
      (∀i, Stable (a i) (b i)) →
      (∑i, complexity (a i) (b i)) = complexity g n →
      ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      (∏i, cuspVolume G (a i) (b i))/cuspVolume G g n ≤
        Θ*(U^Q/β)*(Q:ℝ)*(∏i,Real.Gamma (complexity (a i) (b i)))/
          Real.Gamma (complexity g n) := by
  obtain ⟨U,hU,hupper⟩ := shenWu_volume_upper_proof P
  obtain ⟨β,κ,hβ,hκ,hlower⟩ := WP.V5.Spectral.EnvelopeProof.volumeModel_full_lower P
  refine ⟨U,β,κ,hU,hβ,hκ,?_⟩
  intro g hg n Q hQ a b hs hsum Θ hΘ hΘinv
  have hg2 : 2 ≤ g := hg
  have hgp : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hΘp : 0 < Θ := lt_of_lt_of_le zero_lt_one hΘ
  have hc (i : Fin Q) : 1 ≤ complexity (a i) (b i) := by
    have hi := hs i
    unfold Stable complexity at *
    omega
  have hbudget : (g:ℝ) ≤ complexity g n := by
    exact_mod_cast (show g ≤ complexity g n by unfold complexity; omega)
  have hbase : 1 ≤ (4*Real.pi^2:ℝ) := by nlinarith [Real.pi_gt_three]
  have hl : (β/Θ)*(4*Real.pi^2)^(complexity g n-1)*Real.Gamma (complexity g n)/
      Real.sqrt (complexity g n) ≤ cuspVolume G g n := by
    have hgamma : 0 < Real.Gamma (complexity g n:ℝ) :=
      Real.Gamma_pos_of_pos (hgp.trans_le hbudget)
    calc
      _ ≤ (β/Θ)*(4*Real.pi^2)^(complexity g n-1)*Real.Gamma (complexity g n)/
          Real.sqrt (g:ℝ) := div_le_div_of_nonneg_left (by positivity)
            (Real.sqrt_pos.mpr hgp) (Real.sqrt_le_sqrt hbudget)
      _ = β*((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3)/
          Real.sqrt (g:ℝ)/Θ := by
        rw [mul_assoc (β/Θ), critical_volume_factorial_scale g n hg2]
        ring
      _ ≤ β*((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3)/
          Real.sqrt (g:ℝ)*Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) := by
        have hh := mul_le_mul_of_nonneg_left hΘinv
          (show 0 ≤ β*((2*g+n-3).factorial:ℝ)*(4*Real.pi^2)^(2*g+n-3)/Real.sqrt (g:ℝ) by positivity)
        simpa only [div_eq_mul_inv] using hh
      _ ≤ _ := by
        rw [Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)]
        convert hlower g hg n using 1
        ring
  have hh := WP.Critical.cut_gamma_ratio_algebra Q (complexity g n) hQ
    (fun i => complexity (a i) (b i)) hc hsum
    (fun i => cuspVolume G (a i) (b i)) (cuspVolume G g n)
    U (β/Θ) (4*Real.pi^2)
    (fun _ => ENNReal.toReal_nonneg) hU (div_pos hβ hΘp) hbase
    (fun i => by
      rw [Geometry.cuspVolume_eq_volumeModel P G (a i) (b i) (hs i)]
      exact hupper (a i) (b i) (hs i)) hl
  convert hh using 1; field_simp

/-- The component-count factor is absorbed into one fixed exponential base,
uniformly over every number Q of actual components. -/
theorem actual_product_gamma_ratio_exponential (P : PsiTheory)
    (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧
      ∀ g : ℕ, 2 ≤ g → ∀ n Q : ℕ, 1 ≤ Q → ∀ a b : Fin Q → ℕ,
      (∀i, Stable (a i) (b i)) →
      (∑i, complexity (a i) (b i)) = complexity g n →
      ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      (∏i, cuspVolume G (a i) (b i))/cuspVolume G g n ≤
        Θ*B^(Q+1)*(∏i,Real.Gamma (complexity (a i) (b i)))/
          Real.Gamma (complexity g n) := by
  obtain ⟨U,β,κ,hU,hβ,hκ,h⟩ := actual_product_gamma_ratio_retained P G
  let B : ℝ := max 2 (max (2*U) (1/β))
  have hB : 2 ≤ B := le_max_left _ _
  have hUB : 2*U ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hβB : 1/β ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,κ,hB,hκ,?_⟩
  intro g hg n Q hQ a b hs hsum Θ hΘ hΘinv
  have hpow : (Q:ℝ) ≤ (2:ℝ)^Q := by
    have haux : ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^j := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih =>
        have : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        push_cast
        linarith
    exact haux Q
  have hpref : (U^Q/β)*(Q:ℝ) ≤ B^(Q+1) := by
    calc
      _ = U^Q*(Q:ℝ)*(1/β) := by ring
      _ ≤ U^Q*(2:ℝ)^Q*(1/β) := by gcongr
      _ = (2*U)^Q*(1/β) := by rw [mul_pow]; ring
      _ ≤ B^Q*B := mul_le_mul (pow_le_pow_left₀ (by positivity) hUB Q) hβB
        (by positivity) (by positivity)
      _ = _ := (pow_succ B Q).symm
  have hΓ : 0 < Real.Gamma (complexity g n:ℝ) := Real.Gamma_pos_of_pos (by
    exact_mod_cast (show 0 < complexity g n by unfold complexity; omega))
  have hpΓ : 0 ≤ ∏i, Real.Gamma (complexity (a i) (b i):ℝ) := by
    apply prod_nonneg
    intro i _
    have hi := hs i
    exact (Real.Gamma_pos_of_pos (by exact_mod_cast
      (show 0 < complexity (a i) (b i) by unfold Stable complexity at *; omega))).le
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpref (show 0 ≤ Θ by linarith)) (div_nonneg hpΓ hΓ.le)
  exact (h g hg n Q hQ a b hs hsum Θ hΘ hΘinv).trans
    (by convert hh using 1 <;> ring)

end WP.V5.Spectral.AllGenusWeightProof
