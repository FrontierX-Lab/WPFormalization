import Papers.WP.Proof.HigherOrder.SecondTransportFinite

noncomputable section
namespace WP.HigherOrder

lemma cubicIncrement_coefficients_from_evaluations (p : ℕ) (Y : ℝ) :
    let f := cubicIncrement p Y
    f.coeff 0 = f.eval 0 ∧
      f.coeff 1 = -11/6*f.eval 0+3*f.eval 1-3/2*f.eval 2+1/3*f.eval 3 ∧
      f.coeff 2 = f.eval 0-5/2*f.eval 1+2*f.eval 2-1/2*f.eval 3 ∧
      f.coeff 3 = -1/6*f.eval 0+1/2*f.eval 1-1/2*f.eval 2+1/6*f.eval 3 := by
  have h0 := cubicIncrement_eval_coeff p Y 0
  have h1 := cubicIncrement_eval_coeff p Y 1
  have h2 := cubicIncrement_eval_coeff p Y 2
  have h3 := cubicIncrement_eval_coeff p Y 3
  dsimp only
  norm_num only [zero_pow, OfNat.ofNat_ne_zero, mul_zero, add_zero,
    one_pow, mul_one] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end WP.HigherOrder
