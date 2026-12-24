import Papers.WP.Proof.Analysis.EndpointFirstOrderAlgebra

noncomputable section
namespace WP.Analysis.V5

lemma unit_first_order_quotient (a b x y C D h : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hh : 1 ≤ h) (hypos : 1/2 ≤ y)
    (hx : |x-(1+a/h)| ≤ C/h^2) (hy : |y-(1+b/h)| ≤ D/h^2) :
    |x/y-(1+(a-b)/h)| ≤
      2*(C+(1+|a-b|)*D+|a-b| *|b|)/h^2 := by
  have hh0 : 0 < h := by linarith
  have hyp : 0 < y := by linarith
  have he : x/y-(1+(a-b)/h) =
      ((x-(1+a/h))-(1+(a-b)/h)*(y-(1+b/h))-(a-b)*b/h^2)/y := by
    field_simp
    ring
  have hunit : |1+(a-b)/h| ≤ 1+|a-b| := by
    calc
      _ ≤ 1+|a-b|/h := by simpa only [abs_one,abs_div,abs_of_pos hh0] using abs_add_le 1 ((a-b)/h)
      _ ≤ 1+|a-b| := by gcongr; exact div_le_self (abs_nonneg _) hh
  have hn : |(x-(1+a/h))-(1+(a-b)/h)*(y-(1+b/h))-(a-b)*b/h^2| ≤
      (C+(1+|a-b|)*D+|a-b| *|b|)/h^2 := by
    calc
      _ ≤ |x-(1+a/h)|+|(1+(a-b)/h)*(y-(1+b/h))|+|(a-b)*b/h^2| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ = |x-(1+a/h)|+|1+(a-b)/h| *|y-(1+b/h)|+|a-b| *|b|/h^2 := by
        rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (sq_nonneg h)]
      _ ≤ C/h^2+(1+|a-b|)*(D/h^2)+|a-b| *|b|/h^2 := by
        exact add_le_add (add_le_add hx (mul_le_mul hunit hy (abs_nonneg _) (by positivity))) le_rfl
      _ = _ := by ring
  rw [he,abs_div,abs_of_pos hyp]
  calc
    _ ≤ ((C+(1+|a-b|)*D+|a-b| *|b|)/h^2)/y := div_le_div_of_nonneg_right hn hyp.le
    _ ≤ ((C+(1+|a-b|)*D+|a-b| *|b|)/h^2)/(1/2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hypos
    _ = _ := by ring

end WP.Analysis.V5
