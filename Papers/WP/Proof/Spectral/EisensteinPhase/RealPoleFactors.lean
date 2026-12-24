import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic

/-! Finite real-pole factors for the actual critical boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter
open scoped Topology BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

/-- The factor cancels a pole at the real parameter σ and has its
denominator zero at the reflected parameter across the critical line. -/
def realPoleFactor (σ : ℝ) (s : ℂ) : ℂ :=
  (s-(σ:ℂ))/(s-(1-(σ:ℂ)))

theorem realPoleFactor_den_ne {σ : ℝ} (hσ : (1/2:ℝ)<σ) {s : ℂ}
    (hs : (1/2:ℝ)≤Complex.re s) : s-(1-(σ:ℂ)) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.zero_re] at he
  linarith

theorem realPoleFactor_analyticAt {σ : ℝ} (hσ : (1/2:ℝ)<σ) {s : ℂ}
    (hs : (1/2:ℝ)≤Complex.re s) : AnalyticAt ℂ (realPoleFactor σ) s :=
  (analyticAt_id.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
    (realPoleFactor_den_ne hσ hs)

theorem realPoleFactor_order {σ : ℝ} (hσ : (1/2:ℝ)<σ) {s : ℂ}
    (hs : (1/2:ℝ)≤Complex.re s) :
    meromorphicOrderAt (realPoleFactor σ) s =
      if (σ:ℂ)=s then (1:WithTop ℤ) else 0 := by
  classical
  let num : ℂ→ℂ := fun z => z-(σ:ℂ)
  let den : ℂ→ℂ := fun z => z-(1-(σ:ℂ))
  have hNA : AnalyticAt ℂ num s := analyticAt_id.sub analyticAt_const
  have hDA : AnalyticAt ℂ den s := analyticAt_id.sub analyticAt_const
  have hD : den s≠0 := realPoleFactor_den_ne hσ hs
  have hDAord : meromorphicOrderAt den s = 0 :=
    (hDA.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mpr hD
  change meromorphicOrderAt (num / den) s = _
  rw [meromorphicOrderAt_div hNA.meromorphicAt hDA.meromorphicAt,hDAord,sub_zero]
  by_cases he : (σ:ℂ)=s
  · subst s
    simp only [ite_true,num,meromorphicOrderAt_id_sub_const]
  · rw [ite_eq_right he]
    exact (hNA.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mpr (sub_ne_zero.mpr (Ne.symm he))

theorem realPoleFactor_norm_le_one {σ : ℝ} (hσ : (1/2:ℝ)<σ) {s : ℂ}
    (hs : (1/2:ℝ)≤Complex.re s) : ‖realPoleFactor σ s‖≤1 := by
  have hD := realPoleFactor_den_ne hσ hs
  have hNorm : ‖s-(σ:ℂ)‖ ≤ ‖s-(1-(σ:ℂ))‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.one_re,Complex.one_im,sub_zero]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hσ.le)]
  rw [realPoleFactor,norm_div]
  exact (div_le_one₀ (norm_pos_iff.mpr hD)).mpr hNorm

private theorem realPoleFactor_num_ne_boundary {σ : ℝ} (hσ : (1/2:ℝ)<σ) (r : ℝ) :
    (1/2:ℂ)+(r:ℂ)*Complex.I-(σ:ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  norm_num [Complex.add_re,Complex.sub_re,Complex.mul_re] at he
  linarith

theorem realPoleFactor_norm_boundary {σ : ℝ} (hσ : (1/2:ℝ)<σ) (r : ℝ) :
    ‖realPoleFactor σ ((1/2:ℂ)+(r:ℂ)*Complex.I)‖=1 := by
  let s : ℂ := (1/2:ℂ)+(r:ℂ)*Complex.I
  have hs : Complex.re s=1/2 := by norm_num [s,Complex.add_re,Complex.mul_re]
  have hD := realPoleFactor_den_ne hσ hs.ge
  have hNorm : ‖s-(σ:ℂ)‖ = ‖s-(1-(σ:ℂ))‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.one_re,Complex.one_im,sub_zero,hs]
    ring
  rw [realPoleFactor,norm_div,hNorm,div_self (norm_ne_zero_iff.mpr hD)]

/-- The normal derivative of the logarithm of the exact pole factor at
the critical line is the negative scalar Poisson kernel. -/
theorem real_logDeriv_realPoleFactor_boundary {σ : ℝ} (hσ : (1/2:ℝ)<σ) (r : ℝ) :
    (logDeriv (realPoleFactor σ) ((1/2:ℂ)+(r:ℂ)*Complex.I)).re =
      -(2*(σ-1/2)/((σ-1/2)^2+r^2)) := by
  let s : ℂ := (1/2:ℂ)+(r:ℂ)*Complex.I
  have hs : Complex.re s=1/2 := by norm_num [s,Complex.add_re,Complex.mul_re]
  have hi : s.im=r := by norm_num [s,Complex.add_im,Complex.mul_im]
  let num : ℂ→ℂ := fun z => z-(σ:ℂ)
  let den : ℂ→ℂ := fun z => z-(1-(σ:ℂ))
  have hn : num s≠0 := realPoleFactor_num_ne_boundary hσ r
  have hd : den s≠0 := realPoleFactor_den_ne hσ hs.ge
  have hn' : HasDerivAt num 1 s := by simpa only [sub_zero] using (hasDerivAt_id' s).sub_const (σ:ℂ)
  have hd' : HasDerivAt den 1 s := by simpa only [sub_zero] using (hasDerivAt_id' s).sub_const (1-(σ:ℂ))
  change (logDeriv (num/den) s).re=_
  rw [logDeriv_div s hn hd hn'.differentiableAt hd'.differentiableAt,
    Complex.sub_re,logDeriv,logDeriv,Pi.div_apply,Pi.div_apply,hn'.deriv,hd'.deriv]
  simp only [num,den,Complex.div_re,Complex.one_re,Complex.one_im,one_mul,zero_mul,zero_div,add_zero,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    sub_zero,hs,hi,pow_two]
  have hP : (1/2-σ)*(1/2-σ)+r*r=(σ-1/2)*(σ-1/2)+r*r := by ring
  have hQ : (1/2-(1-σ))*(1/2-(1-σ))+r*r=(σ-1/2)*(σ-1/2)+r*r := by ring
  rw [hP,hQ,←sub_div]
  ring

#print axioms realPoleFactor_order
#print axioms realPoleFactor_norm_le_one
#print axioms realPoleFactor_norm_boundary
#print axioms real_logDeriv_realPoleFactor_boundary

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
