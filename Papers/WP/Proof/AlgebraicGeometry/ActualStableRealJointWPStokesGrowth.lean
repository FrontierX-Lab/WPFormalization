import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesGrowthSegment

/-! Horizontal integration in the logarithmic coordinate controls the cusp primitive. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem growth {F : ℂ → E} {R C : ℝ} {N : ℕ}
    (hc : 0 < C) (hs : ∀ v : ℂ, v.re < R → ContDiffAt ℝ ∞ F v)
    (hd : ∀ v : ℂ, v.re < R → -π ≤ v.im → v.im ≤ π →
      ∀ d : ℂ, ‖d‖ ≤ 1 → ‖fderiv ℝ F v d‖ ≤ C * (1 + |v.re|) ^ N * Real.exp v.re) :
    (∃ B : ℝ, ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖F (Complex.log w)‖ ≤ B) ∧
      Tendsto (fun w => fderiv ℝ F (Complex.log w) Complex.I) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  obtain ⟨K, hk, hK⟩ := growth_factor N hc
  let T := min (R - 1) 0
  have ht : T < R := (min_le_left _ _).trans_lt (sub_lt_self _ one_pos)
  have ht' : T ≤ 0 := min_le_right _ _
  have hl : Tendsto (fun w : ℂ => (Complex.log w).re) (𝓝[≠] 0) atBot := by
    simp only [Complex.log_re]
    exact Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have hu := hl.eventually (eventually_le_atBot T)
  constructor
  · let g := fun y : ℝ => F ((T : ℂ) + y * Complex.I)
    have hg : Continuous g := by
      apply continuous_iff_continuousAt.mpr
      intro y
      exact (hs _ (show ((T : ℂ) + y * Complex.I).re < R by simpa)).continuousAt.comp
        (f := fun u : ℝ => (T : ℂ) + u * Complex.I) (by fun_prop)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -π) (b := π)).bddAbove_image hg.norm.continuousOn
    refine ⟨2 * K * Real.exp (T / 2) + M, ?_⟩
    filter_upwards [hu] with w hw
    let z := Complex.log w
    let q := fun x : ℝ => (x : ℂ) + z.im * Complex.I
    have ha : ‖g z.im‖ ≤ M :=
      hM (mem_image_of_mem _ ⟨(Complex.neg_pi_lt_log_im w).le, Complex.log_im_le_pi w⟩)
    have hb (x : ℝ) (hx : x ∈ Icc z.re T) : ∃ v : E, HasDerivAt (F ∘ q) v x ∧
        ‖v‖ ≤ K * Real.exp (x / 2) := by
      have hp : (q x).re < R := by simpa [q] using hx.2.trans_lt ht
      have hq : HasDerivAt q 1 x := by
        simpa only [Complex.ofReal_one] using
          (hasDerivAt_id' x).ofReal_comp.add_const ((z.im : ℂ) * Complex.I)
      refine ⟨_, ((hs _ hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hq, ?_⟩
      have hu' := hd _ hp (by simpa [q, z] using (Complex.neg_pi_lt_log_im w).le)
        (by simpa [q, z] using Complex.log_im_le_pi w) 1 (by simp)
      simp only [q, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero] at hu'
      exact hu'.trans (hK x (hx.2.trans ht'))
    have hv := exponential_segment hk hw hb
    have he : q z.re = z := Complex.re_add_im z
    change ‖g z.im - F (q z.re)‖ ≤ _ at hv
    rw [he, norm_sub_rev] at hv
    exact (norm_le_norm_sub_add (F z) (g z.im)).trans (add_le_add hv ha)
  have hl' : Tendsto (fun w : ℂ => (Complex.log w).re / 2) (𝓝[≠] 0) atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [hl.eventually (eventually_le_atBot (2 * b))] with w hw
    linarith
  have h := (Real.tendsto_exp_atBot.comp hl').const_mul K
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [hu] with w hw
  exact (hd _ (hw.trans_lt ht) (Complex.neg_pi_lt_log_im w).le
    (Complex.log_im_le_pi w) Complex.I Complex.norm_I.le).trans (hK _ (hw.trans ht'))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
