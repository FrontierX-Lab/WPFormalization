import Papers.WP.Proof.Analysis.Painleve.FullLaplaceDomain

noncomputable section
namespace WP.Analysis.PainleveCommonRealization
open Complex Set PainleveBorel

/-- On the actual right half-plane, the rotated logarithm has exactly the
same determination as the principal logarithm after subtracting iπ/2. -/
lemma log_quarter_mul_of_re_pos {y : ℂ} (hy : 0 < y.re) :
    Complex.log (Complex.I * y) = quarterBranch + Complex.log y := by
  have hy0 : y ≠ 0 := by intro he; simp [he] at hy
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  have hm : Complex.arg Complex.I + Complex.arg y ∈ Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I]
    constructor <;> linarith [Real.pi_pos]
  rw [Complex.log_mul Complex.I_ne_zero hy0 hm, Complex.log_I]
  congr 1
  unfold quarterBranch
  push_cast
  ring

lemma fifthRoot_quarter_eq_of_re_pos {x : ℂ} (hx : 0 < x.re) :
    PainleveRotatedNative.fifthRoot quarterBranch x = PainleveNativeActual.fifthRoot x := by
  have hxr : 0 < (x / (PainleveNativeActual.action : ℂ)).re := by
    rw [Complex.div_ofReal_re]
    exact div_pos hx PainleveNativeActual.action_pos
  unfold PainleveRotatedNative.fifthRoot PainleveNativeActual.fifthRoot
  rw [exp_quarterBranch, mul_div_assoc, log_quarter_mul_of_re_pos hxr]
  congr 1
  ring

lemma coordinate_quarter_eq_of_re_pos {x : ℂ} (hx : 0 < x.re) :
    PainleveRotatedNative.coordinate quarterBranch x = PainleveNativeActual.coordinate x := by
  unfold PainleveRotatedNative.coordinate PainleveNativeActual.coordinate
  rw [fifthRoot_quarter_eq_of_re_pos hx]

end WP.Analysis.PainleveCommonRealization
