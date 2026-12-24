import Papers.WP.Proof.HigherOrder.V5ExponentialKernel
import Papers.WP.Proof.HigherOrder.NormalizedCoefficientMajorants
import Papers.WP.Proof.HigherOrder.MergerMajorant

set_option autoImplicit false

/-! Actual FE3 kernel operators in the v5 single-weight exponential degree norm.
Only finitely many local child coefficients occur in each induction step. -/
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma single_weight_coeff_mul_bound {𝕜 : Type*} [NormedCommRing 𝕜]
    (f g : PowerSeries 𝕜) (F G : WP.HigherOrder.Series) (S : ℝ) (hS : 0 ≤ S) (n : ℕ)
    (hF : ∀ k, 0 ≤ PowerSeries.coeff k F) (hG : ∀ k, 0 ≤ PowerSeries.coeff k G)
    (hf : ∀ k : ℕ, k ≤ n → ‖PowerSeries.coeff k f‖ ≤ S ^ k * PowerSeries.coeff k F)
    (hg : ∀ k : ℕ, k ≤ n → ‖PowerSeries.coeff k g‖ ≤ S ^ k * PowerSeries.coeff k G) :
    ‖PowerSeries.coeff n (f * g)‖ ≤ S ^ n * PowerSeries.coeff n (F * G) := by
  have hsqrt (i : ℕ) : Real.sqrt S ^ (2 * i) = S ^ i := by
    rw [pow_mul, Real.sq_sqrt hS]
  simpa only [hsqrt] using scaled_coeff_mul_bound f g F G (Real.sqrt S)
    (Real.sqrt_nonneg S) n hF hG (by simpa only [hsqrt] using hf) (by simpa only [hsqrt] using hg)

lemma complex_shift_single_weight_degree_majorant (c : ℂ) (S E : ℝ)
    (f : PowerSeries ℂ) (e : WP.HigherOrder.Series) (K j : ℕ)
    (hK : K ≤ j) (hc : ‖c‖ ≤ 1) (hS : (j : ℝ) ≤ S) (hE : 0 ≤ E)
    (he : ∀ i : ℕ, 0 ≤ PowerSeries.coeff i e)
    (hf : ∀ i : ℕ, i ≤ K → ‖PowerSeries.coeff i f‖ ≤
      S ^ i * PowerSeries.coeff i e * E) :
    ‖PowerSeries.coeff K (ComplexCanonical.complexityShift c f)‖ ≤
      S ^ K * PowerSeries.coeff K ((PowerSeries.exp ℝ) * e) * E := by
  have hb := complex_shift_single_weight_majorant c S f
    (fun i => PowerSeries.coeff i e * E) K j hK hc hS
      (fun i => mul_nonneg (he i) hE) (by intro i hi; simpa only [mul_comm, mul_left_comm, mul_assoc] using hf i hi)
  have heq : PowerSeries.mk (fun i => PowerSeries.coeff i e * E) = e * PowerSeries.C E := by
    ext i
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul_C]
  rw [heq, ← mul_assoc, PowerSeries.coeff_mul_C] at hb
  simpa only [ComplexCanonical.complexityShift, ComplexCanonical.shiftVariable, mul_assoc] using hb

lemma actual_merger_kernel_exponential_majorant {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ∀ (σ S : ℝ) (j : ℕ), 0 ≤ σ → σ ≤ σ₁ → (j : ℝ) ≤ S →
      ∀ (F : ComplexCanonical.HierarchyJet) (e : WP.HigherOrder.Series),
      (∀ i : ℕ, 0 ≤ PowerSeries.coeff i e) → ∀ (t : ℕ) (d : List ℕ),
      (∀ i : ℕ, i ≤ j → ∀ v : List ℕ, v.length = d.length →
        ‖PowerSeries.coeff i (F.profile v)‖ ≤ S ^ i * PowerSeries.coeff i e * Real.exp (σ * v.sum)) →
      ∀ k : ℕ, k < d.length → ∀ n : ℕ, n ≤ j →
      Summable (fun l : ℕ => if 1 ≤ t + d[k]! + l then
        WP.Analysis.complexWeightCoeff R l z * PowerSeries.coeff n
          (ComplexCanonical.complexityShift 1 (F.profile (mergerProfile t d l k))) else 0) ∧
      ‖PowerSeries.coeff n (ComplexCanonical.coefficientSum (fun l : ℕ =>
        if 1 ≤ t + d[k]! + l then PowerSeries.C (WP.Analysis.complexWeightCoeff R l z) *
          ComplexCanonical.complexityShift 1 (F.profile (mergerProfile t d l k)) else 0))‖ ≤
        C₀ * S ^ n * PowerSeries.coeff n ((PowerSeries.exp ℝ) * e) * Real.exp (σ * (t :: d).sum) := by
  obtain ⟨C₀, hC₀, hop⟩ := exponential_coefficient_sum_bound hρ hgap hK 0
  refine ⟨C₀, hC₀, ?_⟩
  intro R z hw σ S j hσ0 hσ hS F e he t d hprofile k hk n hn
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hS
  have hEN := coeff_mul_nonneg exp_coeff_nonneg he
  let L : ℕ → PowerSeries ℂ := fun l => if 1 ≤ t + d[k]! + l then
    ComplexCanonical.complexityShift 1 (F.profile (mergerProfile t d l k)) else 0
  have hL (l : ℕ) : ‖PowerSeries.coeff n (L l)‖ ≤
      (S ^ n * PowerSeries.coeff n ((PowerSeries.exp ℝ) * e)) *
        ((l : ℝ) + 1) ^ 0 * Real.exp (σ * ((t :: d).sum + l)) := by
    by_cases hl : 1 ≤ t + d[k]! + l
    · dsimp only [L]
      rw [if_pos hl]
      have hlen : (mergerProfile t d l k).length = d.length := by
        simp only [mergerProfile, List.length_cons, List.length_eraseIdx_of_lt hk]
        omega
      have hsum : (mergerProfile t d l k).sum ≤ (t :: d).sum + l := by
        obtain ⟨herase, _⟩ := sum_eraseIdx_component d k hk
        simp only [mergerProfile, List.sum_cons] at *
        omega
      have hb := complex_shift_single_weight_degree_majorant 1 S
        (Real.exp (σ * (mergerProfile t d l k).sum)) _ e n j hn (by norm_num) hS
        (Real.exp_pos _).le he (fun i hi => hprofile i (hi.trans hn) _ hlen)
      simp only [pow_zero, mul_one]
      exact hb.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hσ0))
        (mul_nonneg (pow_nonneg hS0 _) (hEN n)))
    · simp only [L, if_neg hl, map_zero, norm_zero, pow_zero, mul_one]
      exact mul_nonneg (mul_nonneg (pow_nonneg hS0 _) (hEN n)) (Real.exp_pos _).le
  have hb := hop (fun l => WP.Analysis.complexWeightCoeff R l z) hw σ hσ
    (t :: d).sum n (S ^ n * PowerSeries.coeff n ((PowerSeries.exp ℝ) * e))
    (mul_nonneg (pow_nonneg hS0 _) (hEN n)) L hL
  constructor
  · convert hb.1 using 1
    funext l
    dsimp [L]
    split_ifs <;> simp
  · have hseries : ComplexCanonical.coefficientSum (fun l =>
        if 1 ≤ t + d[k]! + l then PowerSeries.C (WP.Analysis.complexWeightCoeff R l z) *
          ComplexCanonical.complexityShift 1 (F.profile (mergerProfile t d l k)) else 0) =
        ComplexCanonical.coefficientSum (fun l => PowerSeries.C (WP.Analysis.complexWeightCoeff R l z) * L l) := by
      congr 1
      funext l
      dsimp [L]
      split_ifs <;> simp
    rw [hseries]
    convert hb.2 using 1 <;> ring

lemma actual_handle_kernel_exponential_majorant {ρ σ₁ K : ℝ}
    (hρ : 0 < ρ) (hgap : Real.exp σ₁ < ρ) (hK : 0 < K) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : ℂ → ℂ) (z : ℂ),
      (∀ l : ℕ, ‖WP.Analysis.complexWeightCoeff R l z‖ ≤ K / ρ ^ l) →
      ∀ (σ S : ℝ) (j : ℕ), 0 ≤ σ → σ ≤ σ₁ → (j : ℝ) ≤ S →
      ∀ (F : ComplexCanonical.HierarchyJet) (e : WP.HigherOrder.Series),
      (∀ i : ℕ, 0 ≤ PowerSeries.coeff i e) → ∀ (t : ℕ) (d : List ℕ),
      (∀ i : ℕ, i ≤ j → ∀ v : List ℕ, v.length = d.length + 2 →
        ‖PowerSeries.coeff i (F.profile v)‖ ≤ S ^ i * PowerSeries.coeff i e * Real.exp (σ * v.sum)) →
      ∀ n : ℕ, n ≤ j →
      Summable (fun l : ℕ => WP.Analysis.complexWeightCoeff R l z * PowerSeries.coeff n
        (∑ u ∈ Finset.range (t + l - 1), ComplexCanonical.complexityShift 1
          (F.profile (contractionProfile t d l u)))) ∧
      ‖PowerSeries.coeff n (ComplexCanonical.coefficientSum (fun l : ℕ =>
        PowerSeries.C (WP.Analysis.complexWeightCoeff R l z) *
          ∑ u ∈ Finset.range (t + l - 1), ComplexCanonical.complexityShift 1
            (F.profile (contractionProfile t d l u))))‖ ≤
        C₀ * ((t :: d).sum + 1 : ℝ) * S ^ n *
          PowerSeries.coeff n ((PowerSeries.exp ℝ) * e) * Real.exp (σ * (t :: d).sum) := by
  obtain ⟨C₀, hC₀, hop⟩ := exponential_coefficient_sum_bound hρ hgap hK 1
  refine ⟨C₀, hC₀, ?_⟩
  intro R z hw σ S j hσ0 hσ hS F e he t d hprofile n hn
  have hS0 : 0 ≤ S := (Nat.cast_nonneg j).trans hS
  have hEN := coeff_mul_nonneg exp_coeff_nonneg he
  let E := S ^ n * PowerSeries.coeff n ((PowerSeries.exp ℝ) * e)
  have hE : 0 ≤ E := mul_nonneg (pow_nonneg hS0 _) (hEN n)
  let L : ℕ → PowerSeries ℂ := fun l => ∑ u ∈ Finset.range (t + l - 1),
    ComplexCanonical.complexityShift 1 (F.profile (contractionProfile t d l u))
  have hL (l : ℕ) : ‖PowerSeries.coeff n (L l)‖ ≤
      (((t :: d).sum + 1 : ℝ) * E) * ((l : ℝ) + 1) ^ 1 *
        Real.exp (σ * ((t :: d).sum + l)) := by
    have hpoint (u : ℕ) (hu : u ∈ Finset.range (t + l - 1)) :
        ‖PowerSeries.coeff n (ComplexCanonical.complexityShift 1
          (F.profile (contractionProfile t d l u)))‖ ≤ E * Real.exp (σ * ((t :: d).sum + l)) := by
      have hlen : (contractionProfile t d l u).length = d.length + 2 := by simp [contractionProfile]
      have hsum : (contractionProfile t d l u).sum ≤ (t :: d).sum + l := by
        have hult := Finset.mem_range.mp hu
        simp only [contractionProfile, List.sum_cons]
        omega
      have hb := complex_shift_single_weight_degree_majorant 1 S
        (Real.exp (σ * (contractionProfile t d l u).sum)) _ e n j hn (by norm_num) hS
        (Real.exp_pos _).le he (fun i hi => hprofile i (hi.trans hn) _ hlen)
      exact hb.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hσ0)) hE)
    have hcount : ((t + l - 1 : ℕ) : ℝ) ≤ ((t :: d).sum + 1 : ℝ) * ((l : ℝ) + 1) := by
      have ht : ((t + l - 1 : ℕ) : ℝ) ≤ (t : ℝ) + l := by exact_mod_cast (show t + l - 1 ≤ t + l by omega)
      simp only [List.sum_cons, Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ t) (Nat.cast_nonneg l : (0 : ℝ) ≤ l),
        mul_nonneg (Nat.cast_nonneg d.sum : (0 : ℝ) ≤ d.sum) (Nat.cast_nonneg l : (0 : ℝ) ≤ l),
        Nat.cast_nonneg (α := ℝ) d.sum]
    simp only [L, map_sum]
    calc
      _ ≤ ∑ u ∈ Finset.range (t + l - 1),
          ‖PowerSeries.coeff n (ComplexCanonical.complexityShift 1
            (F.profile (contractionProfile t d l u)))‖ := norm_sum_le _ _
      _ ≤ ∑ _u ∈ Finset.range (t + l - 1), E * Real.exp (σ * ((t :: d).sum + l)) :=
        Finset.sum_le_sum hpoint
      _ = ((t + l - 1 : ℕ) : ℝ) * (E * Real.exp (σ * ((t :: d).sum + l))) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (((t :: d).sum + 1 : ℝ) * ((l : ℝ) + 1)) *
          (E * Real.exp (σ * ((t :: d).sum + l))) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg hE (Real.exp_pos _).le)
      _ = _ := by simp only [pow_one]; ring
  have hb := hop (fun l => WP.Analysis.complexWeightCoeff R l z) hw σ hσ
    (t :: d).sum n (((t :: d).sum + 1 : ℝ) * E) (by positivity) L hL
  refine ⟨hb.1, ?_⟩
  convert hb.2 using 1 <;> dsimp only [E, L] <;> ring

#print axioms single_weight_coeff_mul_bound
#print axioms complex_shift_single_weight_degree_majorant
#print axioms actual_merger_kernel_exponential_majorant
#print axioms actual_handle_kernel_exponential_majorant

end WP.HigherOrder.V5
