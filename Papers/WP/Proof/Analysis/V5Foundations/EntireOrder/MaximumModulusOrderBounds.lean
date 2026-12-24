import Papers.WP.Proof.Analysis.V5Foundations.EntireOrder.ActualEntireOrderDefinitions
/-! The genuine maximum-modulus order follows from two square-root exponential
growth bounds. This generic estimate is proved, not an additional input. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsEntireOrderProof
open Set Filter WP.V5.Task2.Foundations
open scoped Topology

lemma circleMaximum_le_of_sqrt_growth (f:ℂ→ℂ) (_hf:Differentiable ℂ f)
    (A B:ℝ) (hupper:∀z:ℂ,‖f z‖ ≤ A*Real.exp (B*Real.sqrt ‖z‖)) (R:ℝ) (hR:0 ≤ R) :
    circleMaximum f R ≤ A*Real.exp (B*Real.sqrt R) := by
  have hmem : (R:ℂ)∈Metric.sphere 0 R := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]
  have hne : ((fun z:ℂ =>  ‖f z‖) '' Metric.sphere 0 R).Nonempty :=
    ⟨_,mem_image_of_mem _ hmem⟩
  apply csSup_le hne
  rintro x ⟨z,hz,rfl⟩
  have he : ‖z‖=R := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
  simpa only [he] using hupper z

lemma circleMaximum_ge_negative_axis (f:ℂ→ℂ) (hf:Differentiable ℂ f) (R:ℝ) (hR:0 ≤ R) :
    ‖f (-(R:ℂ))‖ ≤ circleMaximum f R := by
  have hb : BddAbove ((fun z:ℂ =>  ‖f z‖) '' Metric.sphere 0 R) :=
    (isCompact_sphere (0:ℂ) R).bddAbove_image hf.continuous.norm.continuousOn
  apply le_csSup hb
  refine ⟨-(R:ℂ),?_,rfl⟩
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]

lemma loglog_sqrt_sandwich (M:ℝ→ℝ) (A B b:ℝ) (hA:0 < A) (hB:0 < B) (hb:0 < b)
    (hupper:∀ᶠR:ℝ in atTop,M R ≤ A*Real.exp (B*Real.sqrt R))
    (hlower:∀ᶠR:ℝ in atTop,Real.exp (b*Real.sqrt R) ≤ M R) :
    Tendsto (fun R:ℝ =>  Real.log (Real.log (1+M R))/Real.log R) atTop (𝓝 (1/2:ℝ)) := by
  let C := B+Real.log (1+A)
  have hlogA : 0 < Real.log (1+A) := Real.log_pos (by linarith)
  have hC : 0 < C := by dsimp [C];linarith
  have hlim (q:ℝ) : Tendsto (fun R:ℝ =>  (1/2:ℝ)+Real.log q/Real.log R) atTop (𝓝 (1/2:ℝ)) := by
    simpa using (Real.tendsto_log_atTop.const_div_atTop (Real.log q)).const_add (1/2:ℝ)
  have hbounds : ∀ᶠ R:ℝ in atTop,
      (1/2:ℝ)+Real.log b/Real.log R  ≤  Real.log (Real.log (1+M R))/Real.log R ∧
      Real.log (Real.log (1+M R))/Real.log R  ≤  (1/2:ℝ)+Real.log C/Real.log R := by
    filter_upwards [hupper,hlower,eventually_gt_atTop (1:ℝ)] with R hu hl hR
    have hRp : 0 < R := by linarith
    have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRp
    have hs1 : 1 ≤ Real.sqrt R := (Real.le_sqrt (by norm_num) hRp.le).mpr (by linarith)
    have hlogR : 0 < Real.log R := Real.log_pos hR
    have hMp : 0 < M R := (Real.exp_pos _).trans_le hl
    have hbase : b*Real.sqrt R ≤ Real.log (1+M R) := by
      have he := Real.log_le_log (Real.exp_pos (b*Real.sqrt R)) (show Real.exp (b*Real.sqrt R)  ≤  1+M R from by linarith)
      simpa only [Real.log_exp] using he
    have hlogpos : 0 < Real.log (1+M R) := (mul_pos hb hs).trans_le hbase
    constructor
    · have hLower := Real.log_le_log (mul_pos hb hs) hbase
      rw [Real.log_mul hb.ne' hs.ne',Real.log_sqrt hRp.le] at hLower
      apply (le_div_iff₀ hlogR).mpr
      have he : ((1/2:ℝ)+Real.log b/Real.log R)*Real.log R =
          Real.log b+Real.log R/2 := by field_simp;ring
      rw [he]
      linarith
    · have hExp : 1 ≤ Real.exp (B*Real.sqrt R) := Real.one_le_exp_iff.mpr (by positivity)
      have hSum : 1+M R ≤ (1+A)*Real.exp (B*Real.sqrt R) := by nlinarith
      have hLog := Real.log_le_log (by linarith : 0 < 1+M R) hSum
      rw [Real.log_mul (by linarith : 1+A≠0) (Real.exp_ne_zero _),Real.log_exp] at hLog
      have hLogC : Real.log (1+M R) ≤ C*Real.sqrt R := by
        have he := mul_le_mul_of_nonneg_left hs1 hlogA.le
        dsimp [C]
        nlinarith
      have hUpper := Real.log_le_log hlogpos hLogC
      rw [Real.log_mul hC.ne' hs.ne',Real.log_sqrt hRp.le] at hUpper
      apply (div_le_iff₀ hlogR).mpr
      have he : ((1/2:ℝ)+Real.log C/Real.log R)*Real.log R =
          Real.log C+Real.log R/2 := by field_simp;ring
      rw [he]
      linarith
  exact (hlim b).squeeze' (hlim C) (hbounds.mono fun _ h =>  h.1) (hbounds.mono fun _ h =>  h.2)

lemma entireOrder_half_of_sqrt_bounds (f:ℂ→ℂ) (hf:Differentiable ℂ f)
    (A B b:ℝ) (hA:0 < A) (hB:0 < B) (hb:0 < b)
    (hupper:∀z:ℂ,‖f z‖ ≤ A*Real.exp (B*Real.sqrt ‖z‖))
    (hlower:∀ᶠR:ℝ in atTop,Real.exp (b*Real.sqrt R) ≤ ‖f (-(R:ℂ))‖) :
    entireOrder f=1/2 := by
  apply (loglog_sqrt_sandwich (circleMaximum f) A B b hA hB hb ?_ ?_).limsup_eq
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    exact circleMaximum_le_of_sqrt_growth f hf A B hupper R hR
  · filter_upwards [hlower,eventually_ge_atTop (0:ℝ)] with R hl hR
    exact hl.trans (circleMaximum_ge_negative_axis f hf R hR)

end WP.V5.FoundationsEntireOrderProof
