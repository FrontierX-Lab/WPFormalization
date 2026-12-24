import Papers.WP.Proof.HigherOrder.V5ExponentialMerger

/-! The full genuine nonseparating FE3 contribution in the single-weight norm. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_nonseparatingSeries_exponential_majorant {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ∀ (σ S : ℝ) (j : ℕ), 0 ≤ σ → σ ≤ σ₁ → ((j + 1 : ℕ) : ℝ) ≤ S →
      ∀ (F : ComplexCanonical.HierarchyJet) (e c g : WP.HigherOrder.Series),
      (∀ i : ℕ, 0 ≤ PowerSeries.coeff i e) → (∀ i : ℕ, 0 ≤ PowerSeries.coeff i c) →
      (∀ i : ℕ, 0 ≤ PowerSeries.coeff i g) → ∀ (t : ℕ) (d : List ℕ),
      (∀ i : ℕ, i ≤ j → ∀ v : List ℕ, v.length = d.length + 2 →
        ‖PowerSeries.coeff i (F.profile v)‖ ≤ S ^ i * PowerSeries.coeff i e * Real.exp (σ * v.sum)) →
      (∀ i : ℕ, i ≤ j → ‖PowerSeries.coeff i (F.cusp (d.length + 2))‖ ≤ S ^ i * PowerSeries.coeff i c) →
      (∀ i : ℕ, i ≤ j → ‖PowerSeries.coeff i (F.genus (d.length + 1))‖ ≤ S ^ i * PowerSeries.coeff i g) →
      ‖PowerSeries.coeff (j + 1) (ComplexCanonical.nonseparatingSeries R z F t d)‖ ≤
        2 * C₀ * ‖ComplexCanonical.kernelA R z‖ *
          (2 * ((t :: d).sum : ℝ) + (t :: d).length + 1) * S ^ j *
            PowerSeries.coeff j (((PowerSeries.exp ℝ) ^ 3) * c * g * e) * Real.exp (σ * (t :: d).sum) := by
  obtain ⟨C₀, hC₀, hkernel⟩ := actual_handle_kernel_exponential_majorant hρ hgap hK
  refine ⟨C₀, hC₀, ?_⟩
  intro R z hw σ S j hσ0 hσ hS F e c g he hc hg t d hprofile hcusp hgenus
  have hSj : (j : ℝ) ≤ S :=
    (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast (show j ≤ j + 1 by omega)).trans hS
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hSj
  let m := (t :: d).sum
  let N := 2 * (m : ℝ) + (t :: d).length + 1
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hmN : (m : ℝ) + 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) (t :: d).length]
  let E := (PowerSeries.exp ℝ) * e
  let G := (PowerSeries.exp ℝ) * c
  have hE := coeff_mul_nonneg exp_coeff_nonneg he
  have hG := coeff_mul_nonneg exp_coeff_nonneg hc
  let Q : WP.HigherOrder.Series := PowerSeries.C (C₀ * N * Real.exp (σ * m)) * E
  have hQ (n : ℕ) : 0 ≤ PowerSeries.coeff n Q := by
    simp only [Q, PowerSeries.coeff_C_mul]
    exact mul_nonneg (by positivity) (hE n)
  let H : PowerSeries ℂ := ComplexCanonical.coefficientSum (fun l =>
    PowerSeries.C (WP.Analysis.complexWeightCoeff R l z) *
      ∑ u ∈ Finset.range (t + l - 1), ComplexCanonical.complexityShift 1
        (F.profile (contractionProfile t d l u)))
  have hH (n : ℕ) (hn : n ≤ j) : ‖PowerSeries.coeff n H‖ ≤ S ^ n * PowerSeries.coeff n Q := by
    have hb := (hkernel R z hw σ S j hσ0 hσ hSj F e he t d hprofile n hn).2
    have hle : C₀ * ((t :: d).sum + 1 : ℝ) * S ^ n * PowerSeries.coeff n E * Real.exp (σ * m) ≤
        C₀ * N * S ^ n * PowerSeries.coeff n E * Real.exp (σ * m) := by
      gcongr
      exact hE n
    exact hb.trans (hle.trans_eq (by simp only [Q, PowerSeries.coeff_C_mul]; ring))
  have hCS (n : ℕ) (hn : n ≤ j) :
      ‖PowerSeries.coeff n (ComplexCanonical.complexityShift 1 (F.cusp (d.length + 2)))‖ ≤
        S ^ n * PowerSeries.coeff n G := by
    have hb := complex_shift_single_weight_degree_majorant 1 S 1 (F.cusp (d.length + 2)) c n (j + 1)
      (by omega) (by norm_num) hS (by norm_num) hc (by
        intro i hi
        simpa only [mul_one] using hcusp i (hi.trans hn))
    simpa only [mul_one] using hb
  have hInv (n : ℕ) (hn : n ≤ j) :
      ‖PowerSeries.coeff n ((1 - PowerSeries.C 1 * PowerSeries.X : PowerSeries ℂ)⁻¹)‖ ≤
        S ^ n * PowerSeries.coeff n (PowerSeries.exp ℝ) := by
    have hb := complex_inverse_linear_pow_coeff_single_weight 1 S 1 n (j + 1)
      (by omega) (by norm_num) hS
    have heq : PowerSeries.coeff n (PowerSeries.exp ℝ) = 1 / (n.factorial : ℝ) := by norm_num [PowerSeries.coeff_exp]
    simpa only [pow_one, heq, div_eq_mul_inv, one_mul] using hb
  have hProd := single_weight_coeff_mul_bound
    ((1 - PowerSeries.C 1 * PowerSeries.X : PowerSeries ℂ)⁻¹)
    (ComplexCanonical.complexityShift 1 (F.cusp (d.length + 2)) * (F.genus (d.length + 1) * H))
    (PowerSeries.exp ℝ) (G * (g * Q)) S hS0 j exp_coeff_nonneg
    (coeff_mul_nonneg hG (coeff_mul_nonneg hg hQ)) hInv (by
      intro n hn
      exact single_weight_coeff_mul_bound _ _ G (g * Q) S hS0 n hG (coeff_mul_nonneg hg hQ)
        (fun i hi => hCS i (hi.trans hn)) (by
          intro i hi
          exact single_weight_coeff_mul_bound _ _ g Q S hS0 i hg hQ
            (fun k hk => hgenus k (hk.trans (hi.trans hn)))
            (fun k hk => hH k (hk.trans (hi.trans hn)))))
  have hser : ComplexCanonical.nonseparatingSeries R z F t d =
      PowerSeries.C (2 * ComplexCanonical.kernelA R z) * (PowerSeries.X ^ 1 *
        (((1 - PowerSeries.C 1 * PowerSeries.X : PowerSeries ℂ)⁻¹) *
          (ComplexCanonical.complexityShift 1 (F.cusp (d.length + 2)) * (F.genus (d.length + 1) * H)))) := by
    dsimp [ComplexCanonical.nonseparatingSeries, H, contractionProfile]
    unfold ComplexCanonical.shiftVariable
    ring
  have hmaj : (PowerSeries.exp ℝ) * (G * (g * Q)) =
      PowerSeries.C (C₀ * N * Real.exp (σ * m)) * (((PowerSeries.exp ℝ) ^ 3) * c * g * e) := by
    dsimp [G, Q, E]
    ring
  rw [hmaj, PowerSeries.coeff_C_mul] at hProd
  rw [hser, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, norm_mul, norm_mul]
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo]
  exact (mul_le_mul_of_nonneg_left hProd (by positivity : 0 ≤ 2 * ‖ComplexCanonical.kernelA R z‖)).trans_eq
    (by dsimp [N, m]; ring)

#print axioms actual_nonseparatingSeries_exponential_majorant

end WP.HigherOrder.V5
