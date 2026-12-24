import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.StoppedEnergy

/-! The real exponential estimate for bounded increments, stopped at a genuine crossing. -/

noncomputable section
namespace WP.Probability.SpineClassical
open Finset

lemma exp_sub_twice_sq_le_one_add (x : ℝ) (hx : -(1/2 : ℝ) ≤ x) :
    Real.exp (x-2*x^2) ≤ 1+x := by
  have hx₁ : 0 < 1+x := by linarith
  have hLog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx₁)
  rw [Real.log_inv] at hLog
  have hDiv : x-2*x^2 ≤ x/(1+x) := by
    apply (le_div_iff₀ hx₁).mpr
    nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  have hRat : x/(1+x) = 1-(1+x)⁻¹ := by
    field_simp [hx₁.ne']
    <;> ring
  rw [← Real.exp_log hx₁]
  exact Real.exp_le_exp.mpr (hDiv.trans (by rw [hRat]; linarith))

/-- The exponential uses the observed square sum of the original increments. -/
def optionalBracketExponential (u d : ℕ → ℝ) (θ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (θ*u k-2*θ^2*(∑ i ∈ range k,(d i)^2))

lemma optional_bracket_exponential_succ_le (u d : ℕ → ℝ) (θ : ℝ) (i : ℕ)
    (hu : u (i+1) = u i+d i) (hθd : -(1/2:ℝ) ≤ θ*d i) :
    optionalBracketExponential u d θ (i+1)-optionalBracketExponential u d θ i ≤
      (θ*optionalBracketExponential u d θ i)*d i := by
  let q := optionalBracketExponential u d θ i
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have he : optionalBracketExponential u d θ (i+1) = q*Real.exp (θ*d i-2*(θ*d i)^2) := by
    unfold q
    simp only [optionalBracketExponential]
    rw [sum_range_succ,hu,← Real.exp_add]
    congr 1
    ring
  rw [he]
  have h := mul_le_mul_of_nonneg_left (exp_sub_twice_sq_le_one_add _ hθd) hq
  change q*Real.exp (θ*d i-2*(θ*d i)^2)-q ≤ (θ*q)*d i
  nlinarith only [h]

lemma optional_bracket_exponential_le (u d : ℕ → ℝ) (θ r : ℝ) (k : ℕ)
    (h₀ : u 0 = 0) (hu : ∀ i, u (i+1) = u i+d i) (hθ : 0 ≤ θ)
    (hd : ∀ i < k, |d i| ≤ r) :
    optionalBracketExponential u d θ k ≤ Real.exp (θ*(k:ℝ)*r) := by
  unfold optionalBracketExponential
  apply Real.exp_le_exp.mpr
  have hPos : 0 ≤ 2*θ^2*(∑ i ∈ range k,(d i)^2) := by positivity
  have hU : u k ≤ (k:ℝ)*r := by
    have he : u k = ∑ i ∈ range k,d i := by
      rw [← sub_zero (u k),← h₀,← sum_range_sub u]
      exact sum_congr rfl fun i _ => by rw [hu]; ring
    rw [he]
    calc
      _ ≤ ∑ _i ∈ range k, r := sum_le_sum fun i hi => (le_abs_self _).trans (hd i (mem_range.mp hi))
      _ = _ := by simp [nsmul_eq_mul]
  nlinarith only [hPos,mul_le_mul_of_nonneg_left hU hθ]

/-- The stopped exponential grows by at most a predictable linear transform.
The increments at every included index are the original increments. -/
theorem stopped_optional_bracket_exponential_upper (u d : ℕ → ℝ) (θ : ℝ) (N τ : ℕ)
    (hτ : τ ≤ N) (h₀ : u 0 = 0) (hu : ∀ i, u (i+1) = u i+d i)
    (hθd : ∀ i < N, -(1/2:ℝ) ≤ θ*d i) :
    optionalBracketExponential u d θ τ ≤ 1+
      ∑ i ∈ range N, if i < τ then θ*optionalBracketExponential u d θ i*d i else 0 := by
  rw [sum_range_prefix_indicator _ _ _ hτ]
  have hBase : optionalBracketExponential u d θ 0 = 1 := by
    simp [optionalBracketExponential,h₀]
  have hEq : optionalBracketExponential u d θ τ-1 = ∑ i ∈ range τ,
      (optionalBracketExponential u d θ (i+1)-optionalBracketExponential u d θ i) := by
    rw [sum_range_sub,hBase]
  have hBound : optionalBracketExponential u d θ τ-1 ≤
      ∑ i ∈ range τ,θ*optionalBracketExponential u d θ i*d i := by
    rw [hEq]
    exact sum_le_sum fun i hi => optional_bracket_exponential_succ_le u d θ i (hu i)
      (hθd i ((mem_range.mp hi).trans_le hτ))
  linarith only [hBound]

lemma stopped_exponential_crossing_bound (u d : ℕ → ℝ) (N : ℕ) (θ a b : ℝ) (hθ : 0 ≤ θ)
    (hV : (∑ i ∈ range N,(d i)^2) ≤ b) (hCross : ∃ k ≤ N, a ≤ u k) :
    let τ := stoppedEnergyFirstIndex N (fun k => a ≤ u k)
    Real.exp (θ*a-2*θ^2*b) ≤ optionalBracketExponential u d θ τ := by
  intro τ
  have hτN : τ ≤ N := stoppedEnergyFirstIndex_le _ _
  obtain ⟨k,hk,hkCross⟩ := hCross
  have hτCross : a ≤ u τ := by
    by_cases hτ : τ < N
    · exact stoppedEnergyFirstIndex_bad_of_lt _ _ hτ
    · have he : τ = N := by omega
      by_cases hkN : k = N
      · rwa [he,← hkN]
      · have hLt : k < stoppedEnergyFirstIndex N (fun k => a ≤ u k) := by
          change k < τ
          omega
        exact False.elim (((stoppedEnergyFirstIndex_gt _ _ _).mp hLt).2 k le_rfl hkCross)
  have hτV : (∑ i ∈ range τ,(d i)^2) ≤ b := by
    exact (sum_le_sum_of_subset_of_nonneg (range_mono hτN) (fun i _ _ => sq_nonneg (d i))).trans hV
  unfold optionalBracketExponential
  apply Real.exp_le_exp.mpr
  exact sub_le_sub (mul_le_mul_of_nonneg_left hτCross hθ)
    (mul_le_mul_of_nonneg_left hτV (by positivity))

end WP.Probability.SpineClassical
