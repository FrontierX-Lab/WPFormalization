import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineTypeDomination.HDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! Own endpoint control of the actual BC critical H.  The positive constants
come from the actual continuous critical F on [0,π], not a uniformity input. -/
noncomputable section
open Set
namespace WP.V5.Brownian.BC.SpineTypeDomination
open Common

theorem Fcrit_uniform_bounds : ∃ c C : ℝ, 0<c ∧ 0<C ∧
    ∀ θ∈Icc 0 Real.pi, c≤Fcrit θ ∧ Fcrit θ≤C := by
  have hne : (Icc (0 : ℝ) Real.pi).Nonempty := ⟨0,by simp [Real.pi_pos.le]⟩
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn hne continuous_Fcrit.continuousOn
  obtain ⟨b,hb,hmax⟩ := isCompact_Icc.exists_isMaxOn hne continuous_Fcrit.continuousOn
  exact ⟨Fcrit a,Fcrit b,Fcrit_pos_closed a ha,Fcrit_pos_closed b hb,
    fun θ hθ => ⟨hmin hθ,hmax hθ⟩⟩

theorem H_add_square_hasDerivAt (c θ : ℝ) :
    HasDerivAt (fun t => H t+c*t^2) (2*θ*(c-Fcrit θ)) θ := by
  convert (H_hasDerivAt θ).add (((hasDerivAt_id θ).pow 2).const_mul c) using 1
  · funext t
    rfl
  · dsimp
    ring

theorem H_lower_quadratic (c : ℝ)
    (hc : ∀ θ∈Icc 0 Real.pi,c≤Fcrit θ) (θ : ℝ) (hθ : θ∈Icc 0 Real.pi) :
    c*(Real.pi^2-θ^2)≤H θ := by
  have hanti : AntitoneOn (fun t => H t+c*t^2) (Icc 0 Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
    · exact CompactCoefficient.continuous_H.continuousOn.add
        (continuous_const.mul (continuous_id.pow 2)).continuousOn
    · intro t ht
      exact (H_add_square_hasDerivAt c t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t∈Icc (0 : ℝ) Real.pi := interior_subset ht
      rw [(H_add_square_hasDerivAt c t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) ht'.1) (sub_nonpos.mpr (hc t ht'))
  have h := hanti hθ (by simp [Real.pi_pos.le]) hθ.2
  dsimp only at h
  rw [CompactCoefficient.H_pi_zero] at h
  nlinarith

theorem H_upper_quadratic (C : ℝ)
    (hC : ∀ θ∈Icc 0 Real.pi,Fcrit θ≤C) (θ : ℝ) (hθ : θ∈Icc 0 Real.pi) :
    H θ≤C*(Real.pi^2-θ^2) := by
  have hmono : MonotoneOn (fun t => H t+C*t^2) (Icc 0 Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
    · exact CompactCoefficient.continuous_H.continuousOn.add
        (continuous_const.mul (continuous_id.pow 2)).continuousOn
    · intro t ht
      exact (H_add_square_hasDerivAt C t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t∈Icc (0 : ℝ) Real.pi := interior_subset ht
      rw [(H_add_square_hasDerivAt C t).deriv]
      exact mul_nonneg (mul_nonneg (by norm_num) ht'.1) (sub_nonneg.mpr (hC t ht'))
  have h := hmono hθ (by simp [Real.pi_pos.le]) hθ.2
  dsimp only at h
  rw [CompactCoefficient.H_pi_zero] at h
  nlinarith

theorem H_linear_boundary_bounds : ∃ c C : ℝ, 0<c ∧ 0<C ∧
    ∀ θ∈Icc 0 Real.pi, c*(Real.pi-θ)≤H θ ∧ H θ≤C*(Real.pi-θ) := by
  obtain ⟨c,C,hc,hC,hbounds⟩ := Fcrit_uniform_bounds
  refine ⟨c*Real.pi,2*C*Real.pi,mul_pos hc Real.pi_pos,by positivity,?_⟩
  intro θ hθ
  have hlo := H_lower_quadratic c (fun t ht => (hbounds t ht).1) θ hθ
  have hup := H_upper_quadratic C (fun t ht => (hbounds t ht).2) θ hθ
  have hdiff : 0≤Real.pi-θ := sub_nonneg.mpr hθ.2
  constructor <;> nlinarith [mul_nonneg hc.le (mul_nonneg hθ.1 hdiff),
    mul_nonneg hC.le (mul_nonneg hdiff hdiff)]

end WP.V5.Brownian.BC.SpineTypeDomination
