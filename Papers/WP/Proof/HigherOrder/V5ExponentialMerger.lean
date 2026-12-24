import Papers.WP.Proof.HigherOrder.V5ExponentialLinearKernel
import Papers.WP.Proof.HigherOrder.PositiveSeriesBounds

/-! The complete actual merger operator, including its scalar factors and the
true merger count. Its path cost is a degree count, not an extra order weight. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_mergerSeries_exponential_majorant {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ∀ (σ S : ℝ) (j : ℕ), 0 ≤ σ → σ ≤ σ₁ → ((j + 1 : ℕ) : ℝ) ≤ S →
      ∀ (F : ComplexCanonical.HierarchyJet) (e c : WP.HigherOrder.Series),
      (∀ i : ℕ, 0 ≤ PowerSeries.coeff i e) → (∀ i : ℕ, 0 ≤ PowerSeries.coeff i c) →
      ∀ (t : ℕ) (d : List ℕ),
      (∀ i : ℕ, i ≤ j → ∀ v : List ℕ, v.length = d.length →
        ‖PowerSeries.coeff i (F.profile v)‖ ≤ S ^ i * PowerSeries.coeff i e * Real.exp (σ * v.sum)) →
      (∀ i : ℕ, i ≤ j → 1 ≤ d.length →
        ‖PowerSeries.coeff i (F.cusp d.length)‖ ≤ S ^ i * PowerSeries.coeff i c) →
      ‖PowerSeries.coeff (j + 1) (ComplexCanonical.mergerSeries R z F t d)‖ ≤
        C₀ * ‖ComplexCanonical.kernelA R z‖ *
          (2 * ((t :: d).sum : ℝ) + (t :: d).length + 1) * S ^ j *
            PowerSeries.coeff j (((PowerSeries.exp ℝ) ^ 3) * c * e) * Real.exp (σ * (t :: d).sum) := by
  obtain ⟨C₀, hC₀, hkernel⟩ := actual_merger_kernel_exponential_majorant hρ hgap hK
  refine ⟨C₀, hC₀, ?_⟩
  intro R z hw σ S j hσ0 hσ hS F e c he hc t d hprofile hcusp
  have hSj : (j : ℝ) ≤ S :=
    (show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast (show j ≤ j + 1 by omega)).trans hS
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hSj
  let m := (t :: d).sum
  let N := 2 * (m : ℝ) + (t :: d).length + 1
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let E := (PowerSeries.exp ℝ) * e
  let G := (PowerSeries.exp ℝ) * c
  have hE := coeff_mul_nonneg exp_coeff_nonneg he
  have hG := coeff_mul_nonneg exp_coeff_nonneg hc
  let Q : WP.HigherOrder.Series := PowerSeries.C (C₀ * N * Real.exp (σ * m)) * E
  have hQ (n : ℕ) : 0 ≤ PowerSeries.coeff n Q := by
    simp only [Q, PowerSeries.coeff_C_mul]
    exact mul_nonneg (by positivity) (hE n)
  by_cases hd : 1 ≤ d.length
  · let H : PowerSeries ℂ := ∑ k ∈ Finset.range d.length, PowerSeries.C (2 * (d[k]! : ℂ) + 1) *
      ComplexCanonical.coefficientSum (fun l => if 1 ≤ t + d[k]! + l then
        PowerSeries.C (WP.Analysis.complexWeightCoeff R l z) *
          ComplexCanonical.complexityShift 1 (F.profile (mergerProfile t d l k)) else 0)
    have hH (n : ℕ) (hn : n ≤ j) : ‖PowerSeries.coeff n H‖ ≤ S ^ n * PowerSeries.coeff n Q := by
      have hcount : (∑ k ∈ Finset.range d.length, (2 * (d[k]! : ℝ) + 1)) ≤ N := by
        have hs := sum_range_getElem d (fun k : ℕ => (k : ℝ))
        have hc' : (d.map (fun k : ℕ => (k : ℝ))).sum = (d.sum : ℝ) :=
          (map_list_sum (Nat.castAddMonoidHom ℝ) d).symm
        rw [hc'] at hs
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        dsimp [N, m]
        simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [Nat.cast_nonneg (α := ℝ) t]
      simp only [H, map_sum, PowerSeries.coeff_C_mul]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ k ∈ Finset.range d.length, (2 * (d[k]! : ℝ) + 1) *
            (C₀ * S ^ n * PowerSeries.coeff n E * Real.exp (σ * m)) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [norm_mul]
          have hfac : (2 * (d[k]! : ℂ) + 1) = ((2 * d[k]! + 1 : ℕ) : ℂ) := by push_cast; rfl
          rw [hfac, Complex.norm_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          exact mul_le_mul_of_nonneg_left
            ((hkernel R z hw σ S j hσ0 hσ hSj F e he t d hprofile k (Finset.mem_range.mp hk) n hn).2)
              (by positivity)
        _ = (∑ k ∈ Finset.range d.length, (2 * (d[k]! : ℝ) + 1)) *
            (C₀ * S ^ n * PowerSeries.coeff n E * Real.exp (σ * m)) := by rw [← Finset.sum_mul]
        _ ≤ N * (C₀ * S ^ n * PowerSeries.coeff n E * Real.exp (σ * m)) :=
          mul_le_mul_of_nonneg_right hcount
            (mul_nonneg (mul_nonneg (mul_nonneg hC₀.le (pow_nonneg hS0 _)) (hE n)) (Real.exp_pos _).le)
        _ = _ := by simp only [Q, PowerSeries.coeff_C_mul]; ring
    have hCS (n : ℕ) (hn : n ≤ j) :
        ‖PowerSeries.coeff n (ComplexCanonical.complexityShift 1 (F.cusp d.length))‖ ≤
          S ^ n * PowerSeries.coeff n G := by
      have hb := complex_shift_single_weight_degree_majorant 1 S 1 (F.cusp d.length) c n (j + 1)
        (by omega) (by norm_num) hS (by norm_num) hc (by
          intro i hi
          simpa only [mul_one] using hcusp i (hi.trans hn) hd)
      simpa only [mul_one] using hb
    have hInv (n : ℕ) (hn : n ≤ j) :
        ‖PowerSeries.coeff n ((1 - PowerSeries.C 1 * PowerSeries.X : PowerSeries ℂ)⁻¹)‖ ≤
          S ^ n * PowerSeries.coeff n (PowerSeries.exp ℝ) := by
      have hb := complex_inverse_linear_pow_coeff_single_weight 1 S 1 n (j + 1)
        (by omega) (by norm_num) hS
      have heq : PowerSeries.coeff n (PowerSeries.exp ℝ) = 1 / (n.factorial : ℝ) :=
        by norm_num [PowerSeries.coeff_exp]
      simpa only [pow_one, heq, div_eq_mul_inv, one_mul] using hb
    have hProd := single_weight_coeff_mul_bound
      ((1 - PowerSeries.C 1 * PowerSeries.X : PowerSeries ℂ)⁻¹)
      (ComplexCanonical.complexityShift 1 (F.cusp d.length) * H)
      (PowerSeries.exp ℝ) (G * Q) S hS0 j exp_coeff_nonneg (coeff_mul_nonneg hG hQ) hInv
      (by
        intro n hn
        exact single_weight_coeff_mul_bound _ _ G Q S hS0 n hG hQ
          (fun i hi => hCS i (hi.trans hn)) (fun i hi => hH i (hi.trans hn)))
    have hser : ComplexCanonical.mergerSeries R z F t d =
        PowerSeries.C (ComplexCanonical.kernelA R z) * (PowerSeries.X ^ 1 *
          (((1 - PowerSeries.C 1 * PowerSeries.X : PowerSeries ℂ)⁻¹) *
            (ComplexCanonical.complexityShift 1 (F.cusp d.length) * H))) := by
      dsimp [ComplexCanonical.mergerSeries, H, mergerProfile]
      unfold ComplexCanonical.shiftVariable
      ring
    have hmaj : (PowerSeries.exp ℝ) * (G * Q) =
        PowerSeries.C (C₀ * N * Real.exp (σ * m)) * (((PowerSeries.exp ℝ) ^ 3) * c * e) := by
      dsimp [G, Q, E]
      ring
    rw [hmaj, PowerSeries.coeff_C_mul] at hProd
    rw [hser, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left hProd (norm_nonneg _)).trans_eq (by dsimp [N, m]; ring)
  · have hd0 : d = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hd0]
    simp only [ComplexCanonical.mergerSeries, List.length_nil, Finset.range_zero,
      Finset.sum_empty, mul_zero, map_zero, norm_zero]
    have hTop : 0 ≤ PowerSeries.coeff j (((PowerSeries.exp ℝ) ^ 3) * c * e) :=
      coeff_mul_nonneg (coeff_mul_nonneg (coeff_pow_nonneg exp_coeff_nonneg 3) hc) he j
    positivity

#print axioms actual_mergerSeries_exponential_majorant

end WP.HigherOrder.V5
