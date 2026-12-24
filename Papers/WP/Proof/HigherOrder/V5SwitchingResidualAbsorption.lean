import Mathlib

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5

lemma entropy_order_monotone (h x y : ℝ) (hh : 0 < h) (hx : 0 < x)
    (hxy : x ≤ y) (hyh : y ≤ h) :
    x*Real.log (Real.exp 1*h/x) ≤ y*Real.log (Real.exp 1*h/y) := by
  have hy : 0 < y := hx.trans_le hxy
  have hlog : 1 ≤ Real.log (Real.exp 1*h/y) := by
    rw [show Real.exp 1*h/y=Real.exp 1*(h/y) by ring,
      Real.log_mul (Real.exp_ne_zero _) (div_ne_zero hh.ne' hy.ne'),Real.log_exp]
    have he : 0 ≤ Real.log (h/y) := Real.log_nonneg ((le_div_iff₀ hy).mpr (by simpa only [one_mul] using hyh))
    linarith
  have hsplit : Real.log (Real.exp 1*h/x)=Real.log (Real.exp 1*h/y)+Real.log (y/x) := by
    rw [←Real.log_mul (div_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hh.ne') hy.ne')
      (div_ne_zero hy.ne' hx.ne')]
    congr 1
    field_simp
  have hsmall : x*Real.log (y/x) ≤ y-x := by
    have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    convert he using 1
    field_simp
  rw [hsplit,mul_add]
  have he := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hxy)
  nlinarith only [hsmall,he]

lemma entropy_factorial_bound (h : ℝ) (N : ℕ) (hh : 0 < h) (hN : 1 ≤ N) :
    Real.exp (-(N:ℝ)*Real.log (Real.exp 1*h/N)) ≤ (N.factorial:ℝ)/h^N := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hfacp : 0 < (N.factorial:ℝ) := by positivity
  have hp := (div_le_iff₀ hfacp).mp (Real.pow_div_factorial_le_exp (N:ℝ) hNp.le N)
  have he : Real.exp (N:ℝ)=(Real.exp 1)^N := by
    simpa only [mul_one] using Real.exp_nat_mul 1 N
  rw [he] at hp
  have heq : Real.exp (-(N:ℝ)*Real.log (Real.exp 1*h/N))=
      (N:ℝ)^N/((Real.exp 1)^N*h^N) := by
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,
      Real.exp_log (div_pos (mul_pos (Real.exp_pos _) hh) hNp)]
    rw [div_pow,mul_pow]
    field_simp
  rw [heq]
  apply (div_le_iff₀ (mul_pos (pow_pos (Real.exp_pos _) N) (pow_pos hh N))).mpr
  convert hp using 1
  field_simp

/-- The exact three simultaneous scalar inequalities in the switching source.
The entropy condition is retained, rather than replaced by a square window. -/
lemma switching_residual_absorption (cp a Bf : ℝ) (hcp : 0 < cp)
    (hsmall : 2*cp < 1) (hentropy : 2*cp*Real.log (Real.exp 1/(2*cp)) < a)
    (hBf : 1 ≤ Bf) (h : ℝ) (hh : 0 < h) (N : ℕ) (hN : 1 ≤ N)
    (hNcap : (N:ℝ) ≤ 2*cp*h) :
    Real.exp (-(N:ℝ)*Real.log (Real.exp 1*h/N)) ≤ Bf^N*(N.factorial:ℝ)/h^N ∧
    Real.exp (-2*cp*Real.log (Real.exp 1/(2*cp))*h) ≤
      Real.exp (-(N:ℝ)*Real.log (Real.exp 1*h/N)) ∧
    Real.exp (-a*h) ≤ Bf^N*(N.factorial:ℝ)/h^N := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN)
  have hFirst := (entropy_factorial_bound h N hh hN).trans
    (div_le_div_of_nonneg_right (show (N.factorial:ℝ) ≤ Bf^N*(N.factorial:ℝ) from by
      have hb : (1:ℝ) ≤ Bf^N := one_le_pow₀ hBf
      nlinarith only [hb,mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ (N.factorial:ℝ) by positivity)])
      (pow_nonneg hh.le N))
  have hSecond : Real.exp (-2*cp*Real.log (Real.exp 1/(2*cp))*h) ≤
      Real.exp (-(N:ℝ)*Real.log (Real.exp 1*h/N)) := by
    have hm := entropy_order_monotone h (N:ℝ) (2*cp*h) hh hNp hNcap
      (by nlinarith only [mul_lt_mul_of_pos_right hsmall hh])
    have heq : Real.exp 1*h/(2*cp*h)=Real.exp 1/(2*cp) := by field_simp
    rw [heq] at hm
    apply Real.exp_le_exp.mpr
    nlinarith only [hm]
  refine ⟨hFirst,hSecond,?_⟩
  exact (Real.exp_le_exp.mpr (by nlinarith only [mul_lt_mul_of_pos_right hentropy hh])).trans
    (hSecond.trans hFirst)

end WP.HigherOrder.V5
