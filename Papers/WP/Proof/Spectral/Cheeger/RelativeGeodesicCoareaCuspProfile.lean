import Papers.WP.Proof.Geometry.PeriodicCutoffs.Derivative
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualEnergyTargets

/-! The logarithmic cutoff on a standard cusp chart used for Step 1 of M.1.
It is invariant under horocycle translations and has hyperbolic gradient
norm at most one. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set
open scoped _root_.Topology
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.PeriodicPartition

def cuspLogCutoff (width height : ℝ) (p : Plane) : ℝ :=
  1 - Real.smoothTransition ((Real.log p.2 - height) / width)

theorem cuspLogCutoff_contDiffOn (width height : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (cuspLogCutoff width height) upperPlane := by
  unfold cuspLogCutoff
  apply contDiffOn_const.sub
  apply Real.smoothTransition.contDiff.comp_contDiffOn
  refine ((contDiff_snd.contDiffOn.log ?_).sub contDiffOn_const).div_const _
  exact fun p hp => (show 0 < p.2 from hp).ne'

theorem cuspLogCutoff_bounds (width height : ℝ) (p : Plane) :
    cuspLogCutoff width height p ∈ Icc (0 : ℝ) 1 := by
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem cuspLogCutoff_eq_one {width height : ℝ} (hw : 0 < width) (p : Plane)
    (h : Real.log p.2 ≤ height) :
    cuspLogCutoff width height p = 1 := by
  simp [cuspLogCutoff, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le)]

theorem cuspLogCutoff_eq_zero {width height : ℝ} (hw : 0 < width) (p : Plane)
    (h : height + width ≤ Real.log p.2) :
    cuspLogCutoff width height p = 0 := by
  have h' : 1 ≤ (Real.log p.2 - height) / width := (le_div_iff₀ hw).mpr (by linarith)
  simp [cuspLogCutoff, Real.smoothTransition.one_of_one_le h']

private theorem cuspLogCutoff_fderiv_apply (width height : ℝ) (p v : Plane)
    (hp : 0 < p.2) :
    fderiv ℝ (cuspLogCutoff width height) p v =
      -(deriv Real.smoothTransition ((Real.log p.2 - height) / width) * (p.2⁻¹ / width)) * v.2 := by
  have hdiff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  let profile : ℝ → ℝ := fun y => 1 - Real.smoothTransition ((Real.log y - height) / width)
  have hbase := ((Real.hasDerivAt_log hp.ne').sub_const height).div_const width
  have hp' : HasDerivAt profile
      (-(deriv Real.smoothTransition ((Real.log p.2 - height) / width) * (p.2⁻¹ / width))) p.2 := by
    exact (((hdiff _).hasDerivAt.comp p.2 hbase).const_sub 1)
  have h := hp'.hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt (cuspLogCutoff width height) _ p at h
  rw [h.fderiv]
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

/-- The hyperbolic derivative of a logarithmic cutoff is bounded by a
single absolute constant divided by its chosen transition width. -/
theorem cuspLogCutoff_derivative_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (width height : ℝ) (p : Plane),
      0 < width → 0 < p.2 → testX (cuspLogCutoff width height) p = 0 ∧
        |p.2 * testY (cuspLogCutoff width height) p| ≤ B / width := by
  have hdiff : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont := hdiff.continuous_deriv (by norm_num)
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hcont.continuousOn
  let B := max b 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hd (x : ℝ) : |deriv Real.smoothTransition x| ≤ B := by
    by_cases h : x ∈ Icc (0 : ℝ) 1
    · exact (by simpa [Real.norm_eq_abs] using hb x h : _ ≤ b).trans (le_max_left _ _)
    · by_cases h0 : x ≤ 0
      · rw [smoothTransition_deriv_zero_left x h0, abs_zero]
        exact hB.le
      · have h1 : 1 ≤ x := by
          by_contra! h2
          exact h ⟨(le_of_not_ge h0), h2.le⟩
        rw [smoothTransition_deriv_zero_right x h1, abs_zero]
        exact hB.le
  refine ⟨B, hB, fun width height p hw hp => ?_⟩
  unfold testX testY
  rw [cuspLogCutoff_fderiv_apply width height p (1, 0) hp,
    cuspLogCutoff_fderiv_apply width height p (0, 1) hp]
  simp only [mul_zero, mul_one, true_and]
  rw [show p.2 * -(deriv Real.smoothTransition ((Real.log p.2 - height) / width) * (p.2⁻¹ / width)) =
      -(deriv Real.smoothTransition ((Real.log p.2 - height) / width) / width) by field_simp,
    abs_neg, abs_div, abs_of_pos hw]
  exact div_le_div_of_nonneg_right (hd _) hw.le

/-- A fixed transition width supplies the required hyperbolic derivative
bound uniformly over all cutoff heights. -/
theorem exists_cuspLogCutoff_width :
    ∃ width : ℝ, 0 < width ∧
      ∀ (height : ℝ) (p : Plane), 0 < p.2 →
        testX (cuspLogCutoff width height) p = 0 ∧
        |p.2 * testY (cuspLogCutoff width height) p| ≤ 1 := by
  obtain ⟨B, hB, hb⟩ := cuspLogCutoff_derivative_bound
  exact ⟨B, hB, fun height p hp => by
    simpa only [div_self hB.ne'] using hb B height p hB hp⟩

theorem cuspLogCutoff_eventually_one {width : ℝ} (hw : 0 < width) (p : Plane)
    (hp : 0 < p.2) :
    ∀ᶠ n : ℕ in atTop, cuspLogCutoff width n p = 1 ∧
      testX (cuspLogCutoff width n) p = 0 ∧ testY (cuspLogCutoff width n) p = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.log p.2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have ht : Real.log p.2 ≤ n := hN.trans (by exact_mod_cast hn)
  refine ⟨cuspLogCutoff_eq_one hw p ht, ?_, ?_⟩
  · unfold testX
    rw [cuspLogCutoff_fderiv_apply width n p (1, 0) hp]
    simp
  · unfold testY
    rw [cuspLogCutoff_fderiv_apply width n p (0, 1) hp,
      smoothTransition_deriv_zero_left _
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hw.le)]
    simp

end WP.Spectral.RelativeGeodesic
