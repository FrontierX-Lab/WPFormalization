import Papers.WP.Proof.Spectral.Huang.Simple.SeparatingCoefficientGrowth
import Papers.WP.Proof.Spectral.Huang.Classical.RepetitionAnalysisClassical
import Papers.WP.Proof.Spectral.Huang.Simple.RepetitionAlgebra

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Finset MeasureTheory Set Real

/-- The auxiliary nonnegative extension is used only for measurability. The
actual repetition series and integral are preserved on their literal domain. -/
theorem repetition_integrability_of_physical (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)
    (W:ℝ→ℝ)(hm:Measurable (fun x:ℝ=>W (max 0 x)))(M:ℝ)(d:ℕ)(hM:0 ≤ M)
    (hb:∀x:ℝ,0<x → |W x| ≤ M*(1+x)^d*exp x) :
    IntegrableOn (repetitionSeries f W) (Ioi 0) volume ∧
      |repetitionIntegral f W| ≤ M*(1+T)^(d+2)*exp T*B := by
  have hcl:=classical_repetition_integrability f T B hf (fun x=>W (max 0 x)) hm M d hM (by
    intro x hx
    rw [max_eq_right hx.le]
    exact hb x hx)
  have he (x:ℝ)(hx:0<x) : repetitionSeries f (fun x=>W (max 0 x)) x=repetitionSeries f W x:=by
    unfold repetitionSeries
    apply tsum_congr
    intro j
    unfold repetitionTerm
    dsimp only
    rw [max_eq_right hx.le]
  refine ⟨hcl.1.congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact he x hx
  · rw [←repetition_integral_congr f (fun x=>W (max 0 x)) W (fun x hx=>by rw [max_eq_right hx.le])]
    exact hcl.2

theorem actual_simple_coefficient_growth (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (n R j:ℕ)(hj:1 ≤ j) : ∃M:ℝ,∃d:ℕ,0 ≤ M ∧ ∀x:ℝ,0 ≤ x →
      |simpleVolumeCoefficient G n R j x| ≤ M*(1+x)^d*exp x := by
  obtain ⟨C,hC,_hexp,hcoeff⟩:=classical_nonseparating_local_volume G
  obtain ⟨M,hM,hsep⟩:=actual_separating_coefficient_growth P G n R j
  let A:ℝ:=((C*(j+1)*(n+1):ℕ):ℝ)^(C*(j+1))
  let d:=max (C*(j+1)) (2*j)
  have hA:0 ≤ A:=by dsimp [A];positivity
  refine ⟨A+M,d,by positivity,?_⟩
  intro x hx
  have hpow₁:(1+x)^(C*(j+1)) ≤ (1+x)^d:=pow_le_pow_right₀ (by linarith) (le_max_left _ _)
  have hpow₂:(1+x)^(2*j) ≤ (1+x)^d:=pow_le_pow_right₀ (by linarith) (le_max_right _ _)
  have hu:|nonseparatingVolumeCoefficient G n j x| ≤ A*(1+x)^d*exp x:=
    (hcoeff n j hj x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow₁ hA) (exp_pos _).le)
  have hs:|separatingKernelCoefficient G n R j x| ≤ M*(1+x)^d*exp x:=
    (hsep x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow₂ hM) (exp_pos _).le)
  exact (abs_add_le _ _).trans ((add_le_add hu hs).trans_eq (by ring))

theorem actual_simple_coefficient_integrable (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (n R j:ℕ)(hj:1 ≤ j)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    IntegrableOn (repetitionSeries f (simpleVolumeCoefficient G n R j)) (Ioi 0) volume := by
  obtain ⟨M,d,hM,hbound⟩:=actual_simple_coefficient_growth P G n R j hj
  exact (repetition_integrability_of_physical f T B hf _ (simple_coefficient_measurable G n R j) M d hM
    (fun x hx=>hbound x hx.le)).1

lemma actual_leading_repetition_integrable (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B) :
    IntegrableOn (repetitionSeries f simpleLeadingKernel) (Ioi 0) volume := by
  have hm:Measurable (fun x:ℝ=>simpleLeadingKernel (max 0 x)):=
    simple_leading_kernel_measurable.comp (measurable_const.max measurable_id)
  apply (repetition_integrability_of_physical f T B hf _ hm 1 0 (by norm_num) ?_).1
  intro x hx
  simpa only [pow_zero,one_mul] using simple_leading_kernel_bound x hx.le

/-- Exact Omega dictionary on positive lengths, proved by literal cancellation. -/
lemma actual_leading_repetition_eq (f:ℝ→ℝ) : repetitionIntegral f simpleLeadingKernel=huangLeadingOrbital f := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ℓ hℓ
  change 0<ℓ at hℓ
  unfold repetitionSeries
  apply tsum_congr
  intro j
  have harg:0<((j+1:ℕ):ℝ)*ℓ/2:=by positivity
  have hs:sinh (((j+1:ℕ):ℝ)*ℓ/2)≠0:=(sinh_pos_iff.mpr harg).ne'
  unfold repetitionTerm simpleLeadingKernel
  rw [ite_eq_right hℓ.ne']
  field_simp [hℓ.ne',hs]

end WP.V5.Spectral.RetainedProof
