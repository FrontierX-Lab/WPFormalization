import Papers.WP.Proof.Analysis.V5SmallIndexGermAndWindow

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.Analysis.V5

lemma quadratic_correction_bound (α β : ℝ) (k : ℕ) :
    |α*(k:ℝ)*((k:ℝ)-1)+β*(k:ℝ)| ≤ (|α|+|β|)*((k:ℝ)+1)^2 := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hab : |(k:ℝ)-1| ≤ (k:ℝ)+1 := by
    simpa only [abs_of_nonneg hk,abs_one] using abs_sub (k:ℝ) 1
  have h1 : |α*(k:ℝ)*((k:ℝ)-1)| ≤ |α| *((k:ℝ)+1)^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hk]
    have hm := mul_le_mul_of_nonneg_left hab (mul_nonneg (abs_nonneg α) hk)
    have hn : |α| *(k:ℝ) ≤ |α| *((k:ℝ)+1) := by nlinarith [abs_nonneg α]
    have hn' := mul_le_mul_of_nonneg_right hn (by positivity : (0:ℝ) ≤ (k:ℝ)+1)
    nlinarith
  have h2 : |β*(k:ℝ)| ≤ |β| *((k:ℝ)+1)^2 := by
    rw [abs_mul,abs_of_nonneg hk]
    have hm := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ ((k:ℝ)+1)^2 by nlinarith) (abs_nonneg β)
    exact hm
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

lemma small_index_quotient_error (h : ℝ) (k : ℕ) (ell a M q R CM CR D : ℝ)
    (hh : 1 ≤ h) (_hCM : 0 ≤ CM) (hCR : 0 ≤ CR) (hD : 0 ≤ D)
    (hlarge : 2*(|ell|+2*CR) ≤ h) (hquad : ((k:ℝ)+1)^2 ≤ 4*h)
    (ha : |a| ≤ D*((k:ℝ)+1)^2)
    (hmodel : |M-(1+(a+ell)/h)| ≤ CM*((k:ℝ)+1)^4/h^2)
    (hratio : |R-(1+ell/h)| ≤ CR*((k:ℝ)+1)/h^2)
    (hrel : M = q*R) :
    |q-(1+a/h)| ≤ 2*(CM+CR*(1+4*D)+|ell| *D)*((k:ℝ)+1)^4/h^2 := by
  have hhp : 0 < h := zero_lt_one.trans_le hh
  have hn : 1 ≤ (k:ℝ)+1 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hn2 : (k:ℝ)+1 ≤ 2*h := by
    have hnh : 0 ≤ (k:ℝ)+1 := by positivity
    have hh2 : h ≤ h^2 := by nlinarith
    have he : ((k:ℝ)+1)^2 ≤ (2*h)^2 := by nlinarith
    exact (sq_le_sq₀ hnh (by positivity : 0 ≤ 2*h)).mp he
  have hR1 : |R-1| ≤ (|ell|+2*CR)/h := by
    calc
      _ ≤ |R-(1+ell/h)|+|ell/h| := by
        convert! abs_add_le (R-(1+ell/h)) (ell/h) using 1;ring
      _ ≤ CR*((k:ℝ)+1)/h^2+|ell|/h := by
        rw [abs_div,abs_of_pos hhp]
        exact add_le_add hratio le_rfl
      _ ≤ (|ell|+2*CR)/h := by
        have hm := mul_le_mul_of_nonneg_left hn2 hCR
        have hd := div_le_div_of_nonneg_right hm (sq_nonneg h)
        calc
          _ ≤ (CR*(2*h))/h^2+|ell|/h := add_le_add hd le_rfl
          _ = _ := by field_simp;ring
  have hhalf : (1/2:ℝ) ≤ |R| := by
    have hl : (|ell|+2*CR)/h ≤ (1/2:ℝ) := (div_le_iff₀ hhp).mpr (by linarith)
    have htri := abs_add_le (1-R) R
    rw [sub_add_cancel,abs_one,abs_sub_comm] at htri
    linarith [hR1.trans hl]
  have ht : |1+a/h| ≤ 1+4*D := by
    calc
      _ ≤ 1+|a|/h := by
        simpa only [abs_one,abs_div,abs_of_pos hhp] using abs_add_le (1:ℝ) (a/h)
      _ ≤ 1+4*D := by
        have hm := mul_le_mul_of_nonneg_left hquad hD
        have hdiv : |a|/h ≤ 4*D := (div_le_iff₀ hhp).mpr (by nlinarith)
        linarith
  have hn14 : (k:ℝ)+1 ≤ ((k:ℝ)+1)^4 := by nlinarith [sq_nonneg (((k:ℝ)+1)^2-1)]
  have hn24 : ((k:ℝ)+1)^2 ≤ ((k:ℝ)+1)^4 := by
    have hn2p : 1 ≤ ((k:ℝ)+1)^2 := by nlinarith
    nlinarith
  have hcross : |ell*a/h^2| ≤ |ell| *D*((k:ℝ)+1)^4/h^2 := by
    rw [abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hhp)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg ell)).trans
      (by nlinarith [mul_nonneg (abs_nonneg ell) hD])
  have hprod : |(R-(1+ell/h))*(1+a/h)| ≤ CR*(1+4*D)*((k:ℝ)+1)^4/h^2 := by
    rw [abs_mul]
    have hm := mul_le_mul hratio ht (abs_nonneg _) (by positivity : 0 ≤ CR*((k:ℝ)+1)/h^2)
    apply hm.trans
    have hmono := mul_le_mul_of_nonneg_left hn14 (mul_nonneg hCR (by positivity : 0 ≤ 1+4*D))
    convert! div_le_div_of_nonneg_right hmono (sq_nonneg h) using 1;ring
  have hid : (q-(1+a/h))*R = (M-(1+(a+ell)/h))-
      (R-(1+ell/h))*(1+a/h)-ell*a/h^2 := by rw [hrel];ring
  have hb : |q-(1+a/h)|/2 ≤ (CM+CR*(1+4*D)+|ell| *D)*((k:ℝ)+1)^4/h^2 := by
    calc
      _ ≤ |q-(1+a/h)| *|R| := by nlinarith [abs_nonneg (q-(1+a/h))]
      _ = |(M-(1+(a+ell)/h))-(R-(1+ell/h))*(1+a/h)-ell*a/h^2| := by rw [←abs_mul,hid]
      _ ≤ |M-(1+(a+ell)/h)|+|(R-(1+ell/h))*(1+a/h)|+|ell*a/h^2| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ CM*((k:ℝ)+1)^4/h^2+CR*(1+4*D)*((k:ℝ)+1)^4/h^2+
          |ell| *D*((k:ℝ)+1)^4/h^2 := add_le_add (add_le_add hmodel hprod) hcross
      _ = _ := by ring
  convert! mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring

end WP.Analysis.V5
