import Papers.WP.Proof.Spectral.Huang.RecordSource.SharpRepetitionComplete

/-! The compatibility form of the original repetition integrability bound. -/

noncomputable section
set_option warningAsError true
namespace WP.V5.Spectral.RetainedProof

open MeasureTheory Set Real Finset
open WP.V5.Spectral.RecordsProof

private theorem zetaThree_le_two : zetaThree ≤ 2 := by
  unfold zetaThree
  refine zeta_three_summable.tsum_le_of_sum_range_le ?_
  intro m
  have hpoint (j : ℕ) :
      1 / (((j + 1 : ℕ) : ℝ)^3) ≤ 2 / ((j : ℝ) + 1) - 2 / ((j : ℝ) + 2) := by
    let t : ℝ := (j : ℝ) + 1
    have ht : 1 ≤ t := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hp : 0 < t := by linarith
    have hp' : 0 < t + 1 := by positivity
    have hEq : 2 / t - 2 / (t + 1) = 2 / (t * (t + 1)) := by
      field_simp [hp.ne', hp'.ne']
      ring
    have hMul : t * (t + 1) ≤ 2 * t^3 := calc
      _ ≤ 2 * t^2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr ht)]
      _ ≤ 2 * t^3 := by
        rw [pow_succ]
        nlinarith [le_mul_of_one_le_right (sq_nonneg t) ht]
    rw [Nat.cast_add, Nat.cast_one, show (j : ℝ) + 2 = t + 1 by dsimp [t]; ring]
    change 1 / t^3 ≤ 2 / t - 2 / (t + 1)
    rw [hEq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul] using hMul
  have hTel (r : ℕ) :
      (∑ j ∈ range r, (2 / ((j : ℝ) + 1) - 2 / ((j : ℝ) + 2))) = 2 - 2 / ((r : ℝ) + 1) := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring_nf
  calc
    _ ≤ ∑ j ∈ range m, (2 / ((j : ℝ) + 1) - 2 / ((j : ℝ) + 2)) :=
      sum_le_sum fun j _ => hpoint j
    _ ≤ _ := by rw [hTel]; exact sub_le_self _ (by positivity)

/-- The original generic Bochner/Tonelli input follows from the verified
source strengths. This keeps the existing theorem signature used downstream. -/
theorem classical_repetition_integrability (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B)
    (W : ℝ → ℝ) (hW : Measurable W) (M : ℝ) (d : ℕ) (hM : 0 ≤ M)
    (hbound : ∀ ℓ : ℝ, 0 < ℓ → |W ℓ| ≤ M * (1 + ℓ)^d * exp ℓ) :
    IntegrableOn (repetitionSeries f W) (Ioi 0) volume ∧
      |repetitionIntegral f W| ≤ M * (1 + T)^(d+2) * exp T * B := by
  obtain ⟨hint, hsharp⟩ := sharp_repetition_integral f W T B M d hf hM hW hbound
  refine ⟨hint, hsharp.trans ?_⟩
  have hZ : zetaThree / 2 ≤ 1 := by linarith [zetaThree_le_two]
  have hT := hf.1
  have hB := hf.2.1
  have hsq : T^2 ≤ (1 + T)^2 := by nlinarith
  calc
    _ = zetaThree / 2 * (M * T^2 * (1 + T)^d * exp T * B) := by ring
    _ ≤ 1 * (M * T^2 * (1 + T)^d * exp T * B) :=
      mul_le_mul_of_nonneg_right hZ (by positivity)
    _ = T^2 * (M * (1 + T)^d * exp T * B) := by ring
    _ ≤ (1 + T)^2 * (M * (1 + T)^d * exp T * B) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := by rw [pow_add]; ring

end WP.V5.Spectral.RetainedProof
