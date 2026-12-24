import Papers.WP.Proof.Spectral.Scalar.CriticalTailDomain

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMovingNumerics
open WP.V5.Task2.CriticalMoving WP.V5.Spectral Real Filter
open scoped Topology

set_option linter.unusedVariables false in
/-- The genuine separating-tail index uses t>=1 and D=t. The elementary
budget lemma permits m=0; this is not an extension of the carrier theorem,
whose positive-complexity hypothesis remains unchanged. -/
theorem critical_separating_tail_domain_proved
    (M θ : ℝ) (hM : 1 ≤ M) (hθ : 0 < θ)
    (hquarter : θ < 1 / 4) (hsmall : θ < 1 / (512 * M ^ 2)) :
    ∀ᶠ g : ℕ in atTop, 3 ≤ g ∧ ∀ n t : ℕ, 1 ≤ t →
      (n + 1 : ℝ) ≤ M * sqrt g → (t : ℝ) ≤ (g : ℝ) ^ θ →
      128 * t * (n + 1) ≤ g ∧
      g ≤ factorialIndex g n ∧ factorialIndex g n ≤ 3 * g ∧
      g ≤ factorialIndex g n - t + 1 ∧
      t ≤ tailCutoff g n ∧
      (factorialIndex g n : ℝ) / (128 * (n + 1 : ℝ)) ≤ (tailCutoff g n : ℝ) ∧
      tailCutoff g n ≤ factorialIndex g n / 2 := by
  have hM0 : 0 < M := by linarith
  have hδ : 0 < (1/2 : ℝ)-θ := by linarith [hsmall]
  have hp : Tendsto (fun g : ℕ => (128*M)*(g : ℝ)^(-((1/2 : ℝ)-θ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul (128*M)
  have hsmallpow := hp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlarge : ∀ᶠ g : ℕ in atTop, M^2 ≤ (g : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (M^2))
  filter_upwards [eventually_ge_atTop (3 : ℕ), hsmallpow, hlarge] with g hg hpow hMg
  refine ⟨hg,?_⟩
  intro n t ht1 hn ht
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hs : 0 ≤ sqrt (g : ℝ) := sqrt_nonneg _
  have hs2 : (sqrt (g : ℝ))^2 = g := sq_sqrt hg0.le
  have hMs : M*sqrt (g : ℝ) ≤ g := by nlinarith [sq_nonneg (sqrt (g : ℝ)-M)]
  have hng : n ≤ g := by
    have h : (n : ℝ) ≤ g := by linarith
    exact_mod_cast h
  have hex : (g : ℝ)^(-((1/2 : ℝ)-θ))*(g : ℝ) = (g : ℝ)^θ*sqrt (g : ℝ) := by
    calc
      _ = (g : ℝ)^(-((1/2 : ℝ)-θ))*(g : ℝ)^(1 : ℝ) := by rw [rpow_one]
      _ = (g : ℝ)^(-((1/2 : ℝ)-θ)+1) := (rpow_add hg0 _ _).symm
      _ = (g : ℝ)^θ*(g : ℝ)^((1/2 : ℝ)) := by rw [← rpow_add hg0]; congr 1; ring
      _ = _ := by rw [← sqrt_eq_rpow]
  have hbudget : (128 : ℝ)*(t : ℝ)*(n+1 : ℝ) ≤ g := by
    calc
      _ ≤ 128*(g : ℝ)^θ*(M*sqrt (g : ℝ)) := by gcongr
      _ = ((128*M)*(g : ℝ)^(-((1/2 : ℝ)-θ)))*(g : ℝ) := by rw [mul_assoc (128*M),hex]; ring
      _ ≤ (g : ℝ) := by nlinarith
  have he : tailOrder (t-1) 0=t := by unfold tailOrder;omega
  have hd : max (0 : ℕ) ((t-1)+1)=t := by omega
  have hc := criticalTailDomain_of_budget g n (t-1) 0 hg hng
    (show 128*tailOrder (t-1) 0*(n+1)≤g by rw [he];exact_mod_cast hbudget)
  simpa only [CriticalTailDomain,he,hd] using hc


end WP.V5.Stage1.CriticalMovingNumerics
