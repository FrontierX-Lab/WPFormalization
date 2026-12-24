import Papers.WP.Proof.Geometry.PeriodicCutoffs.Derivative

/-! A single smooth transition gives the precise two radial derivative
bounds needed by the actual cutoff estimates (K.15) and (K.16). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.FunnelModes

open Set Filter WP.V5.Stage1.PeriodicPartition
open scoped Topology

/-- A model-independent constant controls the two derivatives of all the
original radial cutoffs, including exact values at each end. -/
theorem exists_uniform_funnel_radial_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ R l : ℝ, 0 < l →
      ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
        (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧
        (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
        (∀ r, |deriv χ r| ≤ C / l) ∧
        (∀ r, |deriv (deriv χ) r| ≤ C / l ^ 2) ∧
        deriv χ R = 0 ∧ deriv χ (R+l) = 0 := by
  let φ (t : ℝ) := 1 - Real.smoothTransition t
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.sub Real.smoothTransition.contDiff
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hdφ : Differentiable ℝ φ := hφ₂.differentiable (by norm_num)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hφ₂
  have hdφ' : Differentiable ℝ (deriv φ) := hφ₂.2.2.differentiable (by simp)
  have hBounds (t : ℝ) : 0 ≤ φ t ∧ φ t ≤ 1 :=
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hLeft (t : ℝ) (ht : t ≤ 0) : φ t = 1 := by
    simp [φ, Real.smoothTransition.zero_of_nonpos ht]
  have hRight (t : ℝ) (ht : 1 ≤ t) : φ t = 0 := by
    simp [φ, Real.smoothTransition.one_of_one_le ht]
  have hsmooth : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable (by simp)
  have hDiffφ (x : ℝ) : deriv φ x = -deriv Real.smoothTransition x := by
    change deriv ((fun _ : ℝ => (1 : ℝ)) - Real.smoothTransition) x = _
    simpa only [zero_sub] using ((hasDerivAt_const x (1 : ℝ)).sub (hsmooth x).hasDerivAt).deriv
  have hLD (x : ℝ) (hx : x ≤ 0) : deriv φ x = 0 := by
    rw [hDiffφ, smoothTransition_deriv_zero_left x hx, neg_zero]
  have hRD (x : ℝ) (hx : 1 ≤ x) : deriv φ x = 0 := by
    rw [hDiffφ, smoothTransition_deriv_zero_right x hx, neg_zero]
  have hD0 := hLD 0 le_rfl
  have hD1 := hRD 1 le_rfl
  have hLDD (x : ℝ) (hx : x < 0) : deriv (deriv φ) x = 0 := by
    have h : deriv φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := (gt_mem_nhds hx).mono fun t ht => hLD t ht.le
    simpa only [deriv_const] using h.deriv_eq
  have hRDD (x : ℝ) (hx : 1 < x) : deriv (deriv φ) x = 0 := by
    have h : deriv φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := (lt_mem_nhds hx).mono fun t ht => hRD t ht.le
    simpa only [deriv_const] using h.deriv_eq
  have hI : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn hI hdφ'.continuous.abs.continuousOn
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn hI
    (hφ₂.2.2.continuous_deriv (by simp)).abs.continuousOn
  let C := 1 + |deriv φ x| + |deriv (deriv φ) y|
  have hC : 0 < C := by dsimp only [C]; positivity
  have hD (t : ℝ) : |deriv φ t| ≤ C := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hh : |deriv φ t| ≤ |deriv φ x| := hx ht
      dsimp only [C]
      linarith [abs_nonneg (deriv (deriv φ) y)]
    · rcases lt_or_ge t 0 with h | h
      · simpa only [hLD t h.le, abs_zero] using hC.le
      · have h' : 1 < t := lt_of_not_ge (fun ht' => ht ⟨h, ht'⟩)
        simpa only [hRD t h'.le, abs_zero] using hC.le
  have hDD (t : ℝ) : |deriv (deriv φ) t| ≤ C := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hh : |deriv (deriv φ) t| ≤ |deriv (deriv φ) y| := hy ht
      dsimp only [C]
      linarith [abs_nonneg (deriv φ x)]
    · rcases lt_or_ge t 0 with h | h
      · simpa only [hLDD t h, abs_zero] using hC.le
      · have h' : 1 < t := lt_of_not_ge (fun ht' => ht ⟨h, ht'⟩)
        simpa only [hRDD t h', abs_zero] using hC.le
  refine ⟨C, hC, ?_⟩
  intro R l hl
  let t (r : ℝ) := (r - R) / l
  let χ (r : ℝ) := φ (t r)
  have hS : ContDiff ℝ (⊤ : ℕ∞) χ := hφ.comp ((contDiff_id.sub contDiff_const).div_const l)
  have htD (r : ℝ) : HasDerivAt t l⁻¹ r := by
    simpa only [t, id_eq, one_div] using ((hasDerivAt_id r).sub_const R).div_const l
  have hχD : deriv χ = fun r => deriv φ (t r) * l⁻¹ := by
    funext r
    exact ((hdφ (t r)).hasDerivAt.comp r (htD r)).deriv
  have hχDD (r : ℝ) : deriv (deriv χ) r = deriv (deriv φ) (t r) * l⁻¹ ^ 2 := by
    rw [hχD]
    have h := (((hdφ' (t r)).hasDerivAt.comp r (htD r)).mul_const l⁻¹).deriv
    simpa only [Function.comp_apply, sq, mul_assoc] using h
  have htR : t R = 0 := by simp [t]
  have htEnd : t (R+l) = 1 := by simp [t, hl.ne']
  refine ⟨χ, hS, fun r => hBounds (t r), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact hLeft (t r) (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hl.le)
  · intro r hr
    exact hRight (t r) ((le_div_iff₀ hl).mpr (by linarith))
  · intro r
    rw [hχD, abs_mul, abs_of_pos (inv_pos.mpr hl), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hD (t r)) (inv_nonneg.mpr hl.le)
  · intro r
    rw [hχDD, abs_mul, abs_of_nonneg (sq_nonneg l⁻¹), div_eq_mul_inv, inv_pow]
    exact mul_le_mul_of_nonneg_right (hDD (t r)) (inv_nonneg.mpr (sq_nonneg _))
  · simp [hχD, htR, hD0]
  · simp [hχD, htEnd, hD1]

end WP.V5.Spectral.FunnelModes
