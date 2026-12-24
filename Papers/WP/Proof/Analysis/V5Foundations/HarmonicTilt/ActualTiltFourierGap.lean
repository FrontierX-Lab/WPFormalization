import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltGaussianDamping
/-! A common Fourier gap follows from actual two-atom minorization and a
compact trigonometric curve. No joint local-limit statement is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter
open scoped Topology

lemma unit_pair_uniform_gap (δ:ℝ) (hδ:0 < δ) (hδπ:δ ≤ Real.pi) :
    ∃ M:ℝ,0 ≤ M ∧ M < 2 ∧ ∀t∈Icc (-Real.pi) Real.pi,δ ≤ |t| →
      ‖1+Complex.exp ((t:ℂ)*Complex.I)‖ ≤ M := by
  let T := Icc (-Real.pi) Real.pi ∩ {t:ℝ | δ ≤ |t|}
  have hT : IsCompact T := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hTne : T.Nonempty := by
    refine ⟨Real.pi,⟨by constructor <;> linarith [Real.pi_pos],?_⟩⟩
    change δ ≤ |Real.pi|
    simpa only [abs_of_pos Real.pi_pos] using hδπ
  have hc : Continuous (fun t:ℝ => ‖1+Complex.exp ((t:ℂ)*Complex.I)‖) := by fun_prop
  obtain ⟨t,ht,hmax⟩ := hT.exists_isMaxOn hTne hc.continuousOn
  have ht0 : t≠0 := by
    have hsmall : δ ≤ |t| := ht.2
    intro he
    rw [he,abs_zero] at hsmall
    exact not_le_of_gt hδ hsmall
  have hz : ‖Complex.exp ((t:ℂ)*Complex.I)‖=1 := Complex.norm_exp_ofReal_mul_I t
  have hzne : Complex.exp ((t:ℂ)*Complex.I)≠1 := by
    intro he
    have hcos : Real.cos t=1 := by simpa only [Complex.exp_ofReal_mul_I_re,Complex.one_re] using congrArg Complex.re he
    have htr : -(2*Real.pi) < t ∧ t < 2*Real.pi := by constructor <;> linarith [Real.pi_pos,ht.1.1,ht.1.2]
    exact ht0 ((Real.cos_eq_one_iff_of_lt_of_lt htr.1 htr.2).mp hcos)
  refine ⟨‖1+Complex.exp ((t:ℂ)*Complex.I)‖,norm_nonneg _,norm_one_add_unit_lt_two _ hz hzne,?_⟩
  intro x hx hdx
  exact (isMaxOn_iff.mp hmax) x ⟨hx,hdx⟩

lemma actual_tilt_uniform_gap {η:ℝ} (hη:0 < η)
    (hzero:∀Y∈Icc (0:ℝ) y₀,∀z:ℂ,‖z‖ ≤ 1+η → barH Y z≠0)
    (δ c:ℝ) (hδ:0 < δ) (hδπ:δ ≤ Real.pi) (hc:0 < c) :
    ∃ q:ℝ,0 ≤ q ∧ q < 1 ∧ ∀Y∈Icc (0:ℝ) y₀,∀ρ:ℝ,0 < ρ → ρ < 1+η →
      c ≤ tiltedMass Y ρ 0 → c ≤ tiltedMass Y ρ 1 →
      ∀t∈Icc (-Real.pi) Real.pi,δ ≤ |t| → ‖centeredTilt Y ρ t‖ ≤ q := by
  obtain ⟨M,hM,hM2,hcurve⟩ := unit_pair_uniform_gap δ hδ hδπ
  let q := max 0 (1-2*c+c*M)
  have hq0 : 0 ≤ q := le_max_left _ _
  have hq1 : q < 1 := by
    dsimp [q]
    exact max_lt (by norm_num) (by nlinarith [mul_pos hc (sub_pos.mpr hM2)])
  refine ⟨q,hq0,hq1,?_⟩
  intro Y hY ρ hρ hρR h0 h1 t ht hdt
  have hQ := actual_tilt_law hη hzero Y hY ρ hρ hρR
  have hz : ‖Complex.exp ((t:ℂ)*Complex.I)‖=1 := Complex.norm_exp_ofReal_mul_I t
  have hval := actual_tilt_hasSum hη hzero Y hY ρ hρ hρR (Complex.exp ((t:ℂ)*Complex.I)) hz.le
  have hb := probability_power_series_minorization (tiltedMass Y ρ) (fun n => (hQ.1 n).le)
    hQ.2 _ _ hz hval c hc.le h0 h1
  rw [centeredTilt_norm_real]
  have hmul := mul_le_mul_of_nonneg_left (hcurve t ht hdt) hc.le
  have he : ‖tiltedPGF Y ρ (Complex.exp ((t:ℂ)*Complex.I))‖ ≤ 1-2*c+c*M := by linarith
  exact he.trans (le_max_right _ _)

end WP.V5.FoundationsTiltedSaddleProof
