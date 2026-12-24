import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.DarbouxPointwise

/-! Comparison of positive radial Darboux means in the hyperbolic plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
namespace WP.V5.Spectral.FunnelModes.Harnack

/-- We keep the derivative as a separate function, so regularity at zero
is only needed for the vanishing flux. -/
structure Mean (β : ℝ) where
  m : ℝ → ℝ
  d : ℝ → ℝ
  pos : ∀ t : ℝ, 0 < m t
  cm : Continuous m
  cd : Continuous d
  dm : ∀ t : ℝ, 0 < t → HasDerivAt m (d t) t
  flux : ∀ t : ℝ, 0 < t → HasDerivAt (fun r => Real.sinh r * d r)
    (-Real.sinh t * (β * m t)) t

namespace Mean
variable {β : ℝ}

private theorem constant_of_deriv (f : ℝ → ℝ) (hc : Continuous f)
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt f 0 t) (r : ℝ) (hr : 0 ≤ r) : f r = f 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc.continuousOn
    (fun t ht => hd t ht.1) (intervalIntegrable_const (c := (0 : ℝ)))
  exact sub_eq_zero.mp (by simpa using h.symm)

/-- The Wronskian has vanishing initial flux. -/
theorem proportional (P Q : Mean β) (r : ℝ) (hr : 0 ≤ r) :
    P.m r * Q.m 0 = P.m 0 * Q.m r := by
  let W (s : ℝ) := Real.sinh s * P.d s * Q.m s - P.m s * (Real.sinh s * Q.d s)
  have hc : Continuous W := ((Real.continuous_sinh.mul P.cd).mul Q.cm).sub
    (P.cm.mul (Real.continuous_sinh.mul Q.cd))
  have hW (s : ℝ) (hs : 0 < s) : W s = 0 := by
    have hD (t : ℝ) (ht : 0 < t) : HasDerivAt W 0 t := by
      convert (((P.flux t ht).mul (Q.dm t ht)).sub
        ((P.dm t ht).mul (Q.flux t ht))) using 1
      ring
    rw [constant_of_deriv W hc hD s hs.le]
    simp [W]
  have hRatio (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun x => P.m x / Q.m x) 0 s := by
    have h0 : P.d s * Q.m s - P.m s * Q.d s = 0 := by
      apply mul_left_cancel₀ (Real.sinh_pos_iff.mpr hs).ne'
      rw [mul_zero, ← hW s hs]
      unfold W
      ring
    have h := (P.dm s hs).div (Q.dm s hs) (Q.pos s).ne'
    rw [h0, zero_div] at h
    exact h
  exact (div_eq_div_iff (Q.pos r).ne' (Q.pos 0).ne').mp
    (constant_of_deriv _ (P.cm.div Q.cm (fun x => (Q.pos x).ne')) hRatio _ hr)

theorem decreasing (Q : Mean β) (hβ : 0 ≤ β) : AntitoneOn Q.m (Ici 0) := by
  have hF : AntitoneOn (fun t => Real.sinh t * Q.d t) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (Real.continuous_sinh.mul Q.cd).continuousOn
    · rw [interior_Ici]
      exact fun s hs => (Q.flux s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      change deriv (fun r => Real.sinh r * Q.d r) s ≤ 0
      rw [(Q.flux s hs).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sinh_pos_iff.mpr hs).le)
        (mul_nonneg hβ (Q.pos s).le)
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) Q.cm.continuousOn
  · rw [interior_Ici]
    exact fun s hs => (Q.dm s hs).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs
    change 0 < s at hs
    have h := hF (Set.self_mem_Ici) (mem_Ici.mpr hs.le) hs.le
    rw [(Q.dm s hs).deriv]
    dsimp only at h
    rw [Real.sinh_zero, zero_mul] at h
    exact nonpos_of_mul_nonpos_right h (Real.sinh_pos_iff.mpr hs)

/-- The integral without its constant angular factor. -/
def mass (Q : Mean β) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, Real.sinh t * Q.m t

theorem mass_proportional (P Q : Mean β) (r : ℝ) (hr : 0 ≤ r) :
    P.mass r * Q.m 0 = P.m 0 * Q.mass r := by
  rw [mass, mass, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr] at ht
  dsimp only
  rw [mul_assoc, proportional P Q t ht.1]
  ring

private theorem sinh_integral (r s : ℝ) :
    (∫ t in r..s, Real.sinh t) = Real.cosh s - Real.cosh r :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_cosh t)
    (Real.continuous_sinh.intervalIntegrable _ _)

private theorem mass_lower (Q : Mean β) (hβ : 0 ≤ β) {r : ℝ} (hr : 0 ≤ r) :
    (Real.cosh r - 1) * Q.m r ≤ Q.mass r := by
  rw [← Real.cosh_zero, ← sinh_integral, ← intervalIntegral.integral_mul_const, mass]
  apply intervalIntegral.integral_mono_on hr
    ((Real.continuous_sinh.mul continuous_const).intervalIntegrable _ _)
    ((Real.continuous_sinh.mul Q.cm).intervalIntegrable _ _)
  intro t ht
  exact mul_le_mul_of_nonneg_left (Q.decreasing hβ ht.1 hr ht.2)
    (Real.sinh_nonneg_iff.mpr ht.1)

private theorem mass_upper (Q : Mean β) (hβ : 0 ≤ β) {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    Q.mass s - Q.mass r ≤ (Real.cosh s - Real.cosh r) * Q.m r := by
  have hi (x y : ℝ) : IntervalIntegrable (fun t => Real.sinh t * Q.m t) volume x y :=
    (Real.continuous_sinh.mul Q.cm).intervalIntegrable _ _
  rw [← sinh_integral, ← intervalIntegral.integral_mul_const, mass, mass,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r s), add_sub_cancel_left]
  apply intervalIntegral.integral_mono_on hs (hi r s)
    ((Real.continuous_sinh.mul continuous_const).intervalIntegrable _ _)
  intro t ht
  exact mul_le_mul_of_nonneg_left (Q.decreasing hβ hr (hr.trans ht.1) ht.1)
    (Real.sinh_nonneg_iff.mpr (hr.trans ht.1))

private theorem volume_growth {d : ℝ} (hd : 0 ≤ d) :
    Real.cosh (Real.log 4 + d) - Real.cosh (Real.log 4) ≤
      (Real.exp (2 * d) - 1) * (Real.cosh (Real.log 4) - 1) := by
  have h : 1 ≤ Real.exp d := Real.one_le_exp_iff.mpr hd
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg, Real.exp_add,
    Real.exp_log (by norm_num : (0 : ℝ) < 4), two_mul, Real.exp_add]
  field_simp
  nlinarith only [show 0 ≤ (Real.exp d - 1) * (9 * Real.exp d ^ 2 - 7 * Real.exp d + 1) from
    mul_nonneg (by linarith) (by nlinarith)]

/-- The ball of radius log 4 centered at the first point sits in the enlarged
ball at the second. The area ratio supplies the desired exponent exactly. -/
theorem compare (P Q : Mean β) (hβ : 0 ≤ β) {d : ℝ} (hd : 0 ≤ d)
    (h : P.mass (Real.log 4) ≤ Q.mass (Real.log 4 + d)) :
    P.m 0 ≤ Real.exp (2 * d) * Q.m 0 := by
  let r := Real.log 4
  have hr : 0 < r := Real.log_pos (by norm_num)
  have hP : 0 < Q.mass r :=
    (mul_pos (sub_pos.mpr (Real.one_lt_cosh.mpr hr.ne')) (Q.pos r)).trans_le
      (Q.mass_lower hβ hr.le)
  have hG : Q.mass (r + d) - Q.mass r ≤ (Real.exp (2 * d) - 1) * Q.mass r := by
    refine (Q.mass_upper hβ hr.le (le_add_of_nonneg_right hd)).trans ?_
    refine (mul_le_mul_of_nonneg_right (volume_growth hd) (Q.pos r).le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Q.mass_lower hβ hr.le)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
  apply le_of_mul_le_mul_right _ hP
  rw [← P.mass_proportional Q r hr.le, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h.trans (show Q.mass (r + d) ≤
    Real.exp (2 * d) * Q.mass r by linarith)) (Q.pos 0).le

end Mean
end WP.V5.Spectral.FunnelModes.Harnack
