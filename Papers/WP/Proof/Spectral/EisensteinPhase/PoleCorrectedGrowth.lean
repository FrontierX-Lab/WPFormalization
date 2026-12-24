import Papers.WP.Proof.Spectral.EisensteinPhase.FinitePoleCorrection

/-! A uniform initial bound, a strip bound, and compactness give the
polynomial distance estimate for a holomorphic pole correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

private theorem power_growth_base (z : ℂ) (hz : (0:ℝ)<Complex.re z) (n : ℕ) :
    (Complex.re z)^n ≤ (1+‖z‖)^(3*n) := by
  rw [pow_mul]
  apply pow_le_pow_left₀ hz.le
  have hN : Complex.re z≤‖z‖ := Complex.re_le_norm _
  have hq : 1≤1+‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hq' : 1+‖z‖≤(1+‖z‖)^3 := le_self_pow₀ hq (by decide)
  linarith only [hN,hq']

theorem pole_corrected_growth_of_strip_bounds (φ F : ℂ → ℂ) (n : ℕ)
    (I D : ℝ) (hI : 0 ≤ I) (hD : 0 ≤ D)
    (hF : ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re → AnalyticAt ℂ F z)
    (hInitial : ∀ s : ℂ, (2 : ℝ) ≤ s.re → ‖φ s‖ ≤ I)
    (hMiddle : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖φ s‖ ≤ D * (1 + ‖s‖) ^ (3 * n) / (s.re - 1 / 2) ^ n)
    (hBind : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → (s.im ≠ 0 ∨ 1 < s.re) → ‖F s‖ ≤ ‖φ s‖) :
    ∃ B ≥ 0,
      (∀ z : ℂ, 0 < z.re → ‖F (z + 1 / 2)‖ ≤ B * (1 + ‖z‖) ^ (3 * n) / z.re ^ n) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => ‖F ((x : ℂ) + 1 / 2)‖) := by
  let K : Set ℂ := {s | (1/2:ℝ)≤Complex.re s ∧ Complex.re s≤2 ∧ |s.im|≤1}
  have hKClosed : IsClosed K :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const))
  have hK : IsCompact K := (isCompact_closedBall (0:ℂ) 3).of_isClosed_subset hKClosed (by
    intro s hs
    change (1/2:ℝ)≤Complex.re s ∧ Complex.re s≤2 ∧ |s.im|≤1 at hs
    rw [mem_closedBall,dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
      rw [abs_of_nonneg (by linarith only [hs.1] : (0:ℝ)≤s.re)]
      linarith only [hs.2.1,hs.2.2]))
  obtain ⟨K₀,hK₀⟩ := hK.exists_bound_of_continuousOn (fun s hs =>
    (hF s (show (1/2:ℝ)≤Complex.re s ∧ Complex.re s≤2 ∧ |s.im|≤1 from hs).1).continuousAt.continuousWithinAt)
  let B := max I (max K₀ (D*2^(3*n)))
  have hB : 0≤B := hI.trans (le_max_left _ _)
  refine ⟨B,hB,fun z hz => ?_,?_⟩
  · let s : ℂ := z+1/2
    let d : ℝ := z.re
    have hsRe : Complex.re s=Complex.re z+1/2 := by
      norm_num [s,Complex.add_re,Complex.div_re,Complex.normSq_apply]
    have hs : (1/2:ℝ)<Complex.re s := by rw [hsRe]; linarith only [hz]
    have hMono (b : ℝ) (hb : b≤B) :
        b≤B*(1+‖z‖)^(3*n)/d^n := by
      apply (le_div_iff₀ (pow_pos hz _)).mpr
      exact (mul_le_mul_of_nonneg_right hb (pow_nonneg hz.le _)).trans
        (mul_le_mul_of_nonneg_left (power_growth_base z hz _) hB)
    by_cases hI' : (2:ℝ)≤Complex.re s
    · have hR : 1<Complex.re s := by linarith only [hI']
      exact ((hBind s hs (Or.inr hR)).trans (hInitial s hI')).trans (hMono I (le_max_left _ _))
    · have hS : Complex.re s≤2 := le_of_lt (lt_of_not_ge hI')
      by_cases hIm : 1 ≤ |s.im|
      · have hi : s.im≠0 := by intro h; norm_num [h] at hIm
        have hQ : 1+‖s‖≤2*(1+‖z‖) := by
          have hNorm : ‖s‖≤‖z‖+1/2 := (norm_add_le z (1/2:ℂ)).trans_eq (by norm_num [norm_div])
          linarith only [hNorm,norm_nonneg z]
        have hPow : (1+‖s‖)^(3*n)≤2^(3*n)*(1+‖z‖)^(3*n) := by
          rw [←mul_pow]
          exact pow_le_pow_left₀ (by positivity) hQ _
        have hDD : Complex.re s-1/2=d := by rw [hsRe]; unfold d; ring
        have hDB : D*2^(3*n)≤B := (le_max_right _ _).trans (le_max_right _ _)
        calc
          _ ≤ ‖φ s‖ := hBind s hs (Or.inl hi)
          _ ≤ D*(1+‖s‖)^(3*n)/d^n := by
            simpa only [hDD] using hMiddle s hs hS hIm
          _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ (pow_nonneg hz.le _)
            exact (mul_le_mul_of_nonneg_left hPow hD).trans (by
              rw [←mul_assoc]
              exact mul_le_mul_of_nonneg_right hDB (by positivity))
      · have hmem : s∈K := ⟨hs.le,hS,(lt_of_not_ge hIm).le⟩
        exact (hK₀ s hmem).trans (hMono K₀ ((le_max_left _ _).trans (le_max_right _ _)))
  · refine ⟨I, (eventually_ge_atTop (2:ℝ)).mono ?_⟩
    intro x hx
    have hs : (2:ℝ)≤Complex.re ((x:ℂ)+1/2) := by
      norm_num [Complex.add_re,Complex.div_re,Complex.normSq_apply]
      linarith only [hx]
    have hb : (1/2:ℝ)<Complex.re ((x:ℂ)+1/2) := by linarith only [hs]
    have hc : (1:ℝ)<Complex.re ((x:ℂ)+1/2) := by linarith only [hs]
    exact (hBind _ hb (Or.inr hc)).trans (hInitial _ hs)

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
