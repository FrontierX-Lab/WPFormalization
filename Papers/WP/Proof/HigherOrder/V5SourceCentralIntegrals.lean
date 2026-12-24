import Papers.WP.Proof.HigherOrder.V5SourceActualFourierTail
import Papers.WP.Proof.Volumes.MarkedFourierIntegralTail
import Papers.WP.Proof.HigherOrder.V5FixedMorseExtraction

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.Analysis.V5 WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma local_model_l1_and_integral_error (F M : ℝ → ℂ) (T E A : ℝ) (hT : 0 ≤ T)
    (hF : Integrable F) (hM : IntervalIntegrable M volume (-T) T)
    (hfull : (∫ t : ℝ, ‖F t‖) ≤ A)
    (hpoint : ∀ t ∈ Icc (-T) T, ‖F t-M t‖ ≤ E) :
    (∫ t : ℝ in -T..T, ‖M t‖) ≤ A+2*T*E ∧
    ‖∫ t : ℝ in -T..T, F t-M t‖ ≤ 2*T*E := by
  have hTT : -T ≤ T := by linarith
  have hiF := hF.norm.intervalIntegrable (a := -T) (b := T)
  have hiM := hM.norm
  constructor
  · have hm : (∫ t : ℝ in -T..T, ‖M t‖) ≤ ∫ t : ℝ in -T..T, ‖F t‖+E := by
      apply intervalIntegral.integral_mono_on hTT hiM (hiF.add intervalIntegrable_const)
      intro t ht
      have hb : ‖M t‖ ≤ ‖F t‖+‖F t-M t‖ := by
        calc
          _ = ‖F t-(F t-M t)‖ := by congr 1;ring
          _ ≤ _ := norm_sub_le _ _
      exact hb.trans (add_le_add le_rfl (hpoint t ht))
    rw [intervalIntegral.integral_add hiF intervalIntegrable_const,intervalIntegral.integral_const] at hm
    have hFn : (∫ t : ℝ in -T..T, ‖F t‖) ≤ A := by
      rw [intervalIntegral.integral_of_le hTT]
      exact (setIntegral_le_integral hF.norm (ae_of_all _ (fun t => norm_nonneg _))).trans hfull
    simp only [sub_neg_eq_add,smul_eq_mul] at hm
    nlinarith
  · have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T) (C := E) (by
      intro t ht
      have ht' : t ∈ Ioc (-T) T := by simpa only [uIoc_of_le hTT] using ht
      exact hpoint t ⟨ht'.1.le,ht'.2⟩)
    exact hb.trans_eq (by rw [sub_neg_eq_add,abs_of_nonneg (by linarith : 0≤T+T)];ring)

lemma source_centered_model_axis_integrable (F : ℂ → ℂ) (r T : ℝ) (hT : 0 ≤ T)
    (hTr : T ≤ r) (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 r)) :
    IntervalIntegrable (fun t : ℝ => F ((t:ℂ)*Complex.I)) volume (-T) T := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by linarith : -T ≤ T)
  apply hF.continuousOn.comp (by fun_prop : ContinuousOn (fun t : ℝ => (t:ℂ)*Complex.I) (Icc (-T) T))
  intro t ht
  have htA : |t| ≤ T := abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
  simpa only [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one] using htA.trans hTr

lemma source_central_integrals_from_actual_l1 (P : PsiTheory) (g p k : ℕ)
    (x σ τ b C A : ℝ) (hτ : 0 < τ) (hb : 0 < b) (hC : 0 ≤ C)
    (hh1 : 1 ≤ (complexity g p:ℝ)) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hσ : σ=Real.sqrt ((complexity g p:ℝ)*euler Psi x))
    (hroot : (k:ℝ)=(complexity g p:ℝ)*Psi x) (M : ℂ → ℂ)
    (hperiod : τ*Real.sqrt (complexity g p:ℝ) ≤ Real.pi*σ)
    (hM : IntervalIntegrable (fun t : ℝ => M ((t:ℂ)*Complex.I)) volume
      (-(τ*Real.sqrt (complexity g p:ℝ))) (τ*Real.sqrt (complexity g p:ℝ)))
    (hfull : (∫ t : ℝ, ‖scaledMarkedFourier P g p x t‖) ≤ A)
    (hpoint : ∀ t ∈ Icc (-(τ*Real.sqrt (complexity g p:ℝ))) (τ*Real.sqrt (complexity g p:ℝ)),
      ‖sourceCentered (sourceMarkedFunction P g p) x σ k ((t:ℂ)*Complex.I)-M ((t:ℂ)*Complex.I)‖ ≤
        C*Real.exp (-b*(complexity g p:ℝ))) :
    (∫ t : ℝ in -(τ*Real.sqrt (complexity g p:ℝ))..(τ*Real.sqrt (complexity g p:ℝ)),
      ‖M ((t:ℂ)*Complex.I)‖) ≤ A+4*τ*C/b ∧
    ‖∫ t : ℝ in -(τ*Real.sqrt (complexity g p:ℝ))..(τ*Real.sqrt (complexity g p:ℝ)),
      sourceCentered (sourceMarkedFunction P g p) x σ k ((t:ℂ)*Complex.I)-M ((t:ℂ)*Complex.I)‖ ≤
        (4*τ*C/b)*Real.exp (-(b/2)*(complexity g p:ℝ)) := by
  let h : ℝ := complexity g p
  let T : ℝ := τ*Real.sqrt h
  have hT : 0 ≤ T := by dsimp only [T];positivity
  have hident (t : ℝ) (ht : t ∈ Icc (-T) T) :
      scaledMarkedFourier P g p x t = sourceCentered (sourceMarkedFunction P g p) x σ k ((t:ℂ)*Complex.I) := by
    rw [source_centered_marked_eq,hσ]
    rw [mul_comm (t:ℂ) Complex.I]
    apply scaledMarkedFourier_eq_centered_on_period P g p k x t hroot
    rw [←hσ]
    constructor <;> linarith [ht.1,ht.2]
  have hcmp := local_model_l1_and_integral_error (scaledMarkedFourier P g p x)
    (fun t : ℝ => M ((t:ℂ)*Complex.I)) T (C*Real.exp (-b*h)) A hT
    (scaledMarkedFourier_integrable P g p x hx) hM hfull (fun t ht => by rw [hident t ht];exact hpoint t ht)
  have habsorb : 2*T*(C*Real.exp (-b*h)) ≤ (4*τ*C/b)*Real.exp (-(b/2)*h) := by
    have he := mul_le_mul_of_nonneg_left (linear_sqrt_exponential_bound b h hb hh1)
      (show 0≤2*τ*C by positivity)
    dsimp only [T]
    convert! he using 1 <;> ring
  have hnonexp : Real.exp (-(b/2)*h) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hh0 : 0 ≤ h := (by norm_num : (0:ℝ)≤1).trans hh1
    nlinarith
  constructor
  · exact hcmp.1.trans (add_le_add le_rfl (habsorb.trans
      (mul_le_of_le_one_right (by positivity : 0≤4*τ*C/b) hnonexp)))
  · apply le_trans _ habsorb
    rw [←intervalIntegral.integral_congr (fun t ht => ?_)]
    · exact hcmp.2
    · change t ∈ uIcc (-T) T at ht
      have ht' : t ∈ Icc (-T) T := by simpa only [uIcc_of_le (by linarith : -T≤T)] using ht
      rw [hident t ht']

end WP.HigherOrder.V5
