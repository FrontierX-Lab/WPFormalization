import Mathlib.Analysis.ODE.ExistUnique
import Papers.WP.Proof.Spectral.Funnel.Energy.HalfLineComparison

/-! Reality and strict positivity of the normalized mode in Appendix K.3. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter
open scoped Topology NNReal

private theorem halfLine_mode_nonzero
    (v : ℝ → ℂ) (q : ℝ → ℝ) (a k Q : ℝ) (hk : 0 < k) (hQ : 0 ≤ Q)
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hq : ∀ s ≥ a, k^2 ≤ q s ∧ q s ≤ Q)
    (hODE : ∀ s ≥ a, deriv (deriv v) s = q s • v s)
    (hL2 : IntegrableOn (fun r => ‖v r‖^2) (Ioi a))
    (r : ℝ) (hr : a ≤ r) (hr0 : v r ≠ 0) : ∀ y ≥ r, v y ≠ 0 := by
  intro y hy hzero
  have hfuture : ∀ z ∈ Ici y, v z = 0 := fun z hz =>
    halfLine_mode_zero_of_boundary v q a k hk hv hv' (fun s hs => (hq s hs).1)
      hODE hL2 (hr.trans hy) hzero z hz
  have hd0 : HasDerivWithinAt v 0 (Ici y) y :=
    (hasDerivAt_const y (0 : ℂ)).hasDerivWithinAt.congr hfuture hzero
  have hdy : deriv v y = 0 := by
    rw [← ((hv y).hasDerivAt.hasDerivWithinAt (s := Ici y)).derivWithin (uniqueDiffWithinAt_Ici y),
      hd0.derivWithin (uniqueDiffWithinAt_Ici y)]
  let U (t : ℝ) := (v t,deriv v t)
  let V (t : ℝ) (z : ℂ × ℂ) := (z.2,q t • z.1)
  have hV (t : ℝ) (ht : t ∈ Ioc r y) :
      LipschitzOnWith (1 + ⟨Q,hQ⟩ : ℝ≥0) (V t) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x z
    rw [Prod.dist_eq]
    change max (dist x.2 z.2) (dist (q t • x.1) (q t • z.1)) ≤ (1 + Q)*dist x z
    rw [Prod.dist_eq]
    have hqt := hq t (hr.trans ht.1.le)
    have hqt0 : 0 ≤ q t := (sq_nonneg k).trans hqt.1
    apply max_le
    · exact (le_max_right _ _).trans (le_mul_of_one_le_left
        (le_max_of_le_left dist_nonneg) (by linarith))
    · rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hqt0,← dist_eq_norm]
      exact mul_le_mul (by linarith : q t ≤ 1+Q) (le_max_left _ _) dist_nonneg (by positivity)
  have hU : Continuous U := hv.continuous.prodMk hv'.continuous
  have hd (t : ℝ) (ht : t ∈ Ioc r y) : HasDerivWithinAt U (V t (U t)) (Iic t) t := by
    have h := ((hv t).hasDerivAt.prodMk (hv' t).hasDerivAt).hasDerivWithinAt (s := Iic t)
    simpa only [U,V,hODE t (hr.trans ht.1.le)] using h
  have hVac (t : ℝ) (_ : t ∈ Ioc r y) :
      HasDerivWithinAt (fun _ : ℝ => (0 : ℂ × ℂ)) (V t 0) (Iic t) t := by
    have hV0 : V t 0 = 0 := by ext <;> simp [V]
    rw [hV0]
    exact (hasDerivAt_const t (0 : ℂ × ℂ)).hasDerivWithinAt
  have hEq := ODE_solution_unique_of_mem_Icc_left hV hU.continuousOn hd
    (fun _ _ => mem_univ _) continuousOn_const hVac (fun _ _ => mem_univ _)
    (by simp [U,hzero,hdy])
  have hZ := congrArg Prod.fst (hEq (show r ∈ Icc r y from ⟨le_rfl,hy⟩))
  exact hr0 hZ

/-- Every nonzero L² mode has positive real ratio to its boundary value on
its whole remaining half-line. The imaginary part has zero Dirichlet trace,
and the real ratio cannot cross zero by backward ODE uniqueness. -/
theorem halfLine_mode_normalized_positive
    (v : ℝ → ℂ) (q : ℝ → ℝ) (a k Q : ℝ) (hk : 0 < k) (hQ : 0 ≤ Q)
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hq : ∀ s ≥ a, k^2 ≤ q s ∧ q s ≤ Q)
    (hODE : ∀ s ≥ a, deriv (deriv v) s = q s • v s)
    (hL2 : IntegrableOn (fun r => ‖v r‖^2) (Ioi a))
    (r : ℝ) (hr : a ≤ r) (hr0 : v r ≠ 0) :
    ∀ x ≥ r, 0 < (v x / v r).re ∧ (v x / v r).im = 0 := by
  let L := Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (v r)⁻¹))
  let w := L ∘ v
  have hCompDeriv (f : ℝ → ℂ) (hf : Differentiable ℝ f) :
      deriv (L ∘ f) = L ∘ deriv f := by
    funext t
    exact (L.hasFDerivAt.comp_hasDerivAt t (hf t).hasDerivAt).deriv
  have hw : Differentiable ℝ w := L.differentiable.comp hv
  have hdw : Differentiable ℝ (deriv w) := hCompDeriv v hv ▸ (L.differentiable.comp hv')
  have hwODE (t : ℝ) (ht : a ≤ t) : deriv (deriv w) t = q t • w t := by
    change deriv (deriv (L ∘ v)) t = _
    rw [hCompDeriv v hv,hCompDeriv (deriv v) hv']
    simp only [w, Function.comp_apply, hODE t ht, map_smul]
  have hwL2 : IntegrableOn (fun t => ‖w t‖^2) (Ioi a) := by
    apply Integrable.mono' (hL2.const_mul (‖L‖^2)) ((hw.continuous.norm.pow 2).aestronglyMeasurable)
    filter_upwards with t
    change ‖‖w t‖^2‖ ≤ ‖L‖^2*‖v t‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [w,Function.comp_apply,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (v t)) 2
  have hwFormula (t : ℝ) : w t = ((v t / v r).im : ℂ) := by
    change (((v r)⁻¹ * v t).im : ℂ) = _
    rw [div_eq_mul_inv,mul_comm]
  have hw0 : w r = 0 := by simp [hwFormula,div_self hr0]
  have hIm (t : ℝ) (ht : r ≤ t) : (v t / v r).im = 0 := by
    have h := halfLine_mode_zero_of_boundary w q a k hk hw hdw (fun s hs => (hq s hs).1)
      hwODE hwL2 hr hw0 t ht
    rwa [hwFormula,Complex.ofReal_eq_zero] at h
  have hRe (t : ℝ) (ht : r ≤ t) : (v t / v r).re ≠ 0 := by
    intro h
    have hz : v t / v r = 0 := Complex.ext (by simpa using h) (by simpa using hIm t ht)
    exact halfLine_mode_nonzero v q a k Q hk hQ hv hv' hq hODE hL2 r hr hr0 t ht
      ((div_eq_zero_iff.mp hz).resolve_right hr0)
  intro x hx
  refine ⟨?_,hIm x hx⟩
  let f (t : ℝ) := (v t / v r).re
  have hf : Continuous f := Complex.continuous_re.comp (hv.continuous.div_const _)
  have hf1 : f r = 1 := by simp [f,div_self hr0]
  by_contra! h
  change f x ≤ 0 at h
  have h0 : (0:ℝ) ∈ Icc (f x) (f r) := ⟨h,by rw [hf1]; exact zero_le_one⟩
  obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc' hx hf.continuousOn h0
  exact hRe z hz.1 hz0

end WP.V5.Spectral.FunnelModes
