import Papers.WP.Proof.Analysis.V5SourceLogKernel

noncomputable section
namespace WP.Analysis.V5
open Set Filter MeasureTheory

lemma sourceLogKernel_hasSum (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (-1:ℂ)^(n+1)/(n+2:ℂ)*z^n) (sourceLogKernel z) := by
  let F : ℕ → ℝ → ℂ := fun n t => -(t:ℂ)*(-(t:ℂ)*z)^n
  have hdom {t : ℝ} (ht : t ∈ uIoc (0:ℝ) 1) : t ∈ Icc (0:ℝ) 1 := by
    have ht' : t ∈ Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using ht
    exact ⟨ht'.1.le,ht'.2⟩
  have htNorm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖(t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2
  have hbound (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖F n t‖ ≤ ‖z‖^n := by
    dsimp [F]
    rw [norm_mul,norm_neg,norm_pow,norm_mul,norm_neg]
    calc
      _ ≤ (1:ℝ)*(1*‖z‖)^n := by gcongr <;> exact htNorm t ht
      _ = _ := by rw [one_mul,one_mul]
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasSum (fun n : ℕ => F n t) (-(t:ℂ)/(1+(t:ℂ)*z)) := by
    have hn : ‖-(t:ℂ)*z‖ < 1 := by
      rw [norm_mul,norm_neg]
      exact ((mul_le_mul_of_nonneg_right (htNorm t ht) (norm_nonneg z)).trans_eq (one_mul _)).trans_lt hz
    simpa only [F,neg_mul,sub_neg_eq_add,div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hn).mul_left (-(t:ℂ))
  have hall := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := F) (f := fun t : ℝ => -(t:ℂ)/(1+(t:ℂ)*z))
    (fun n (_ : ℝ) => ‖z‖^n)
    (fun n => (by fun_prop : Continuous (F n)).aestronglyMeasurable)
    (fun n => Eventually.of_forall (fun t ht => hbound n t (hdom ht)))
    (Eventually.of_forall (fun t ht => summable_geometric_of_lt_one (norm_nonneg z) hz))
    intervalIntegrable_const
    (Eventually.of_forall (fun t ht => hs t (hdom ht)))
  have hi (n : ℕ) : (∫ t : ℝ in (0)..1, F n t) =
      (-1:ℂ)^(n+1)/(n+2:ℂ)*z^n := by
    have he : F n = fun t : ℝ => ((-1:ℂ)^(n+1)*z^n)*(t:ℂ)^(n+1) := by
      funext t
      dsimp [F]
      rw [neg_pow,mul_pow,pow_succ,pow_succ]
      ring
    rw [he,intervalIntegral.integral_const_mul]
    simp only [←Complex.ofReal_pow,intervalIntegral.integral_ofReal]
    rw [integral_pow]
    norm_num
    ring
  simpa only [hi,sourceLogKernel] using hall

end WP.Analysis.V5
