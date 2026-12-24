import Papers.WP.Proof.Analysis.Painleve.Borel.BorelConvolution

/-! Explicit weighted bounds for the actual line integrals used in native Borel
continuation. These are operator estimates, not assumed continuation results. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open MeasureTheory Set

lemma norm_segmentConvolution_exp_bound (f g : ℂ → ℂ) (p : ℂ) (b A B : ℝ)
    (hA : 0≤A) (_hB : 0≤B)
    (hf : ∀ t∈Icc (0:ℝ) 1, ‖f ((t:ℂ)*p)‖≤A*Real.exp (b*t*‖p‖))
    (hg : ∀ t∈Icc (0:ℝ) 1, ‖g ((1-(t:ℂ))*p)‖≤B*Real.exp (b*(1-t)*‖p‖)) :
    ‖segmentConvolution f g p‖ ≤ ‖p‖*(A*B*Real.exp (b*‖p‖)) := by
  unfold segmentConvolution
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hb : ∀ t∈Set.uIoc (0:ℝ) 1,
      ‖f ((t:ℂ)*p)*g ((1-(t:ℂ))*p)‖≤A*B*Real.exp (b*‖p‖) := by
    intro t ht
    have ht' : t∈Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using uIoc_subset_uIcc ht
    rw [norm_mul]
    calc
      _ ≤ (A*Real.exp (b*t*‖p‖))*(B*Real.exp (b*(1-t)*‖p‖)) :=
        mul_le_mul (hf t ht') (hg t ht') (norm_nonneg _) (by positivity)
      _ = A*B*(Real.exp (b*t*‖p‖)*Real.exp (b*(1-t)*‖p‖)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

lemma integral_exp_scaled (c : ℝ) (hc : c≠0) :
    (∫ t : ℝ in (0)..1, Real.exp (t*c))=(Real.exp c-1)/c := by
  rw [intervalIntegral.integral_comp_mul_right _ hc]
  simp only [zero_mul, one_mul, integral_exp, Real.exp_zero, smul_eq_mul]
  ring

/-- Uniform exponential decay of the linear Volterra operator after weighting. -/
lemma norm_linearPrimitive_exp_bound (f : ℂ → ℂ) (p : ℂ) (b A : ℝ)
    (hb : 0<b) (hA : 0≤A)
    (hf : ∀ t∈Icc (0:ℝ) 1, ‖f ((t:ℂ)*p)‖≤A*Real.exp (b*t*‖p‖)) :
    ‖p^2 * ∫ t : ℝ in (0)..1, (t:ℂ)*f ((t:ℂ)*p)‖ ≤
      (‖p‖/b)*A*Real.exp (b*‖p‖) := by
  by_cases hp : p=0
  · subst p; simp
  have hr : 0<‖p‖ := norm_pos_iff.mpr hp
  have hbnd : ∀ᵐ t : ℝ, t∈Ioc (0:ℝ) 1 →
      ‖(t:ℂ)*f ((t:ℂ)*p)‖≤A*Real.exp (b*t*‖p‖) := by
    filter_upwards with t ht
    rw [norm_mul, Complex.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hf t ⟨ht.1.le,ht.2⟩)
  have hi := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0:ℝ)≤1) hbnd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have he : (∫ t : ℝ in (0)..1, A*Real.exp (b*t*‖p‖))=
      A*((Real.exp (b*‖p‖)-1)/(b*‖p‖)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hfunc : (fun t : ℝ => Real.exp (b*t*‖p‖)) =
        (fun t : ℝ => Real.exp (t*(b*‖p‖))) := by
      funext t; congr 1; ring
    rw [hfunc]
    exact integral_exp_scaled (b*‖p‖) (by positivity)
  rw [he] at hi
  rw [norm_mul, norm_pow]
  calc
    _ ≤ ‖p‖^2*(A*((Real.exp (b*‖p‖)-1)/(b*‖p‖))) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = (‖p‖/b)*A*(Real.exp (b*‖p‖)-1) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith : Real.exp (b*‖p‖)-1≤Real.exp (b*‖p‖))
      (by positivity)

lemma norm_cubic_exp_bound (c p : ℂ) (b : ℝ) (hb : 0<b) :
    ‖c*p^3‖ ≤ (6*‖c‖/b^3)*Real.exp (b*‖p‖) := by
  have he := Real.pow_div_factorial_le_exp (b*‖p‖) (by positivity : 0≤b*‖p‖) 3
  norm_num [Nat.factorial, mul_pow] at he
  have hpow : ‖p‖^3 ≤ (6/b^3)*Real.exp (b*‖p‖) := by
    rw [show (6/b^3)*Real.exp (b*‖p‖)=6*Real.exp (b*‖p‖)/b^3 by ring]
    apply (le_div_iff₀ (pow_pos hb 3)).mpr
    nlinarith
  rw [norm_mul, norm_pow]
  calc
    _ ≤ ‖c‖*((6/b^3)*Real.exp (b*‖p‖)) :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = _ := by ring

end WP.Analysis.PainleveBorel
