import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalRootSegmentPeriod
import Mathlib.Topology.Order.ProjIcc

/-! The original total literal J has its actual upper trace on the full closed
parameter disk, including both degenerate boundary fibers. Nonvanishing will
use the actual root-segment comparison, not an additional field. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveOriginalSchwarz
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph
open scoped Topology

def originalClosedDomain : Set ℂ := {s | 0 ≤ s.im ∧ ‖s‖ ≤ 21 / 4}

lemma originalClosedDomain_closed : IsClosed originalClosedDomain :=
  (isClosed_le continuous_const Complex.continuous_im).inter
    (isClosed_le continuous_norm continuous_const)
lemma originalClosedDomain_compact : IsCompact originalClosedDomain := by
  exact (isCompact_closedBall (0 : ℂ) (21 / 4)).of_isClosed_subset
    originalClosedDomain_closed (fun s hs => by
      simpa only [mem_closedBall, dist_zero_right] using hs.2)
lemma originalOpen_subset_closed : note9FullDomain ⊆ originalClosedDomain :=
  fun _ hs => ⟨hs.1.le, hs.2.le⟩

lemma originalClosedDomain_closure : closure note9FullDomain = originalClosedDomain := by
  apply Subset.antisymm (closure_minimal originalOpen_subset_closed originalClosedDomain_closed)
  intro s hs
  let f : ℝ → ℂ := fun t => (1 - t : ℝ) * s + (t : ℂ) * (I / 12)
  have hc : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 s) := by
    have hh : Continuous f := by unfold f; fun_prop
    convert hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1
    norm_num [f]
  apply mem_closure_of_tendsto hc
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have hn : ‖f t‖ ≤ (1 - t) * ‖s‖ + t * (1 / 12) := by
    have hh := norm_add_le ((1 - t : ℝ) * s) ((t : ℂ) * (I / 12))
    change ‖f t‖ ≤ ‖((1 - t : ℝ) : ℂ) * s‖ + ‖(t : ℂ) * (I / 12)‖ at hh
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 - t), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht0, norm_div] at hh
    norm_num only [norm_I, Complex.norm_ofNat] at hh
    exact hh
  have he : (f t).im = (1 - t) * s.im + t / 12 := by
    norm_num [f, mul_im, mul_re]
    ring
  exact ⟨by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - t) hs.1],
    by nlinarith [mul_le_mul_of_nonneg_left hs.2 (by linarith : 0 ≤ 1 - t)]⟩

lemma originalClosed_graph_root_continuous (i : Fin 6) :
    ContinuousOn (fun v : ℂ × ℝ => note9Root i v.1 1 v.2)
      (originalClosedDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hP : Continuous (fun v : ℂ × ℝ => nativeCubic (note9Point i 1 v.2) v.1) := by
    unfold nativeCubic note9Point note9Real note9Height
    fun_prop
  have htrace : Continuous (fun v : ℂ × ℝ =>
      -lowerUpperSqrtFormula (nativeCubic (note9Point i 1 v.2) v.1)) :=
    (lowerUpperSqrtFormula_continuous.comp hP).neg
  apply htrace.continuousOn.congr
  intro v hv
  have him : 0 ≤ (nativeCubic (note9Point i 1 v.2) v.1).im := by
    have he : nativeCubic (note9Point i 1 v.2) v.1 =
        nativeCubic (note9Point i 1 v.2) 0 + v.1 := by unfold nativeCubic; ring
    rw [he, add_im]
    linarith [note9Point_cubic_im_nonneg i 1 hv.2, hv.1.1]
  simp only [note9Root, lowerSqrt_eq_upperFormula him]

lemma originalClosed_terminal_ratio_pos {s : ℂ} (hs : s ∈ originalClosedDomain) (t : ℝ) :
    0 < (expandedRatio s 1 t).re := by
  have hP := terminal_cubic_norm_lower t
  have hn : ‖s / nativeCubic (expandedArc 1 t) 0‖ ≤ 7 / 48 := by
    rw [norm_div]
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hP)).mpr
    nlinarith [hs.2]
  have hr := (abs_le.mp (abs_re_le_norm (s / nativeCubic (expandedArc 1 t) 0))).1
  have he : expandedRatio s 1 t = 1 + s / nativeCubic (expandedArc 1 t) 0 := by
    unfold expandedRatio
    have hh : nativeCubic (expandedArc 1 t) s = nativeCubic (expandedArc 1 t) 0 + s := by
      unfold nativeCubic
      ring
    rw [hh, add_div, div_self (expanded_cubic_ne_zero 1 t)]
  rw [he, add_re, one_re]
  linarith

lemma originalClosed_terminal_root_continuous :
    ContinuousOn (fun v : ℂ × ℝ => expandedArcRoot v.1 1 v.2)
      (originalClosedDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hu : Continuous (fun v : ℂ × ℝ => expandedArc 1 v.2) := by
    unfold expandedArc lowerArcPhase
    fun_prop
  have hq : Continuous (fun v : ℂ × ℝ => expandedRatio v.1 1 v.2) := by
    unfold expandedRatio nativeCubic
    exact ((((hu.pow 3).div_const 3).add (hu.pow 2)).add continuous_fst).div
      ((((hu.pow 3).div_const 3).add (hu.pow 2)).add continuous_const)
      (fun v => expanded_cubic_ne_zero 1 v.2)
  exact (terminal_reference_continuous.comp continuous_snd).continuousOn.mul
    (Complex.continuousOn_sqrt.comp hq.continuousOn
      (fun v hv => Or.inl (originalClosed_terminal_ratio_pos hv.1 v.2)))

lemma originalClosed_full_root_continuous (i : Fin 7) :
    ContinuousOn (fun v : ℂ × ℝ => fullPieceRoot i v.1 v.2)
      (originalClosedDomain ×ˢ Icc (0 : ℝ) 1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact originalClosed_terminal_root_continuous
  · simpa only [fullPieceRoot_cast] using originalClosed_graph_root_continuous j

/-- Compact-time clipping is used only to invoke the existing continuous
parameter integral theorem; it agrees exactly throughout the original integral. -/
lemma closed_unitIntegral_continuous {F : ℂ → ℝ → ℂ}
    (hF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2)
      (originalClosedDomain ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s => ∫ t : ℝ in (0 : ℝ)..1, F s t) originalClosedDomain := by
  let T : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  have hT : Continuous T := continuous_projIcc
  have hc : Continuous (fun p : originalClosedDomain × ℝ => F p.1.1 (T p.2)) := by
    have hm : Continuous (fun p : originalClosedDomain × ℝ =>
        (p.1.1, ((T p.2 : Icc (0 : ℝ) 1) : ℝ))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (hT.comp continuous_snd))
    exact hF.comp_continuous hm (fun p => ⟨p.1.2, (T p.2).2⟩)
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun s : originalClosedDomain => fun t : ℝ => F s.1 (T t)) hc 0 1
  rw [continuousOn_iff_continuous_domRestrict]
  convert hi using 1
  funext s
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
  dsimp only [T]
  rw [projIcc_of_mem zero_le_one ht']

/-- This is the original literal total J itself, not a newly chosen Jbar.
At s=0,-4/3 only Rdu continuity is asserted, never regularity of the degenerate lift. -/
theorem originalJ_continuousOn_closed : ContinuousOn positiveNote9Period originalClosedDomain := by
  have hc : ContinuousOn fullLiteralPeriod originalClosedDomain := by
    unfold fullLiteralPeriod fullPiecePeriod
    apply continuousOn_finsetSum
    intro i _
    apply closed_unitIntegral_continuous
    exact (originalClosed_full_root_continuous i).mul
      ((fullPieceVelocity_continuous i).comp continuous_snd).continuousOn
  have he : positiveNote9Period = fullLiteralPeriod := by
    funext s
    rw [positiveNote9Period_eq, fullLiteralPeriod_eq]
  rw [he]
  exact hc


lemma segmentWeight_ge_quarter {t : ℝ} (ht : t ∈ Icc (1 / 8 : ℝ) (7 / 8)) :
    1 / 4 ≤ segmentWeight t := by
  have hu : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hp := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  have hq := segmentWeight_square hu
  have hn := segmentWeight_nonneg t
  nlinarith

lemma lower_sqrt_projection {z : ℂ} (hz : z.im < 0) :
    ‖sqrt z‖ ≤ (sqrt z).re - (sqrt z).im := by
  have hr := lowerSqrt_re_nonneg z
  have hi := sqrt_im_neg_of_im_neg hz
  have hn := Complex.normSq_eq_norm_sq (sqrt z)
  rw [Complex.normSq_apply] at hn
  nlinarith [norm_nonneg (sqrt z)]

lemma lower_sqrt_projection_half {z : ℂ} (hz : z.im < 0) (h : 1 / 4 ≤ ‖z‖) :
    1 / 2 ≤ (sqrt z).re - (sqrt z).im := by
  have hsquare := congrArg norm (lowerSqrt_square z)
  rw [norm_pow] at hsquare
  have hp := lower_sqrt_projection hz
  nlinarith [norm_nonneg (sqrt z)]

lemma rootSegmentProjection_integrable {s : ℂ} (hs : 0 < s.im) :
    IntervalIntegrable (fun t : ℝ => segmentWeight t *
      ((sqrt (segmentZeta s - (t : ℂ))).re - (sqrt (segmentZeta s - (t : ℂ))).im))
      volume 0 1 := by
  have h := rootSegmentIntegral_integrable hs
  have hr : IntervalIntegrable (fun t => (↑(segmentWeight t) *
      sqrt (segmentZeta s - (t : ℂ))).re) volume 0 1 := ⟨h.1.re, h.2.re⟩
  have hi : IntervalIntegrable (fun t => (↑(segmentWeight t) *
      sqrt (segmentZeta s - (t : ℂ))).im) volume 0 1 := ⟨h.1.im, h.2.im⟩
  convert hr.sub hi using 1
  ext t
  simp [Complex.mul_re, Complex.mul_im, mul_sub]

lemma rootSegmentIntegral_norm_lower {s : ℂ} (hs : 0 < s.im) :
    (1 / 128 : ℝ) ≤ ‖rootSegmentIntegral s‖ := by
  let f : ℝ → ℝ := fun t => segmentWeight t *
    ((sqrt (segmentZeta s - (t : ℂ))).re - (sqrt (segmentZeta s - (t : ℂ))).im)
  have hI := rootSegmentProjection_integrable hs
  have hn (t : ℝ) : 0 ≤ f t := by
    have hz : (segmentZeta s - (t : ℂ)).im < 0 := by
      simp only [sub_im, ofReal_im, sub_zero]
      exact segmentZeta_im_neg hs
    exact mul_nonneg (segmentWeight_nonneg t)
      (le_trans (norm_nonneg _) (lower_sqrt_projection hz))
  have hlocal {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
      (hlen : b - a = 1 / 8)
      (hw : ∀ t ∈ Icc a b, t ∈ Icc (1 / 8 : ℝ) (7 / 8))
      (hd : ∀ t ∈ Icc a b, 1 / 4 ≤ ‖segmentZeta s - (t : ℂ)‖) :
      (1 / 64 : ℝ) ≤ ∫ t : ℝ in (0 : ℝ)..1, f t := by
    have hsub := intervalIntegral.integral_mono_interval ha hab hb
      (ae_of_all _ fun t => hn t) hI
    have hi : IntervalIntegrable f volume a b := hI.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc ha hb)
    have he := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 / 8 : ℝ)) volume a b)
      hi (fun t ht => show (1 / 8 : ℝ) ≤ f t from by
        have hz : (segmentZeta s - (t : ℂ)).im < 0 := by
          simp only [sub_im, ofReal_im, sub_zero]
          exact segmentZeta_im_neg hs
        have hp := lower_sqrt_projection_half hz (hd t ht)
        have hq := segmentWeight_ge_quarter (hw t ht)
        dsimp [f]
        nlinarith [segmentWeight_nonneg t])
    simp only [intervalIntegral.integral_const, smul_eq_mul] at he
    rw [hlen] at he
    linarith
  have hb : (1 / 64 : ℝ) ≤ ∫ t : ℝ in (0 : ℝ)..1, f t := by
    by_cases hz : (segmentZeta s).re ≤ 1 / 2
    · apply hlocal (a := 3 / 4) (b := 7 / 8) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      intro t ht
      have hh := (abs_le.mp (abs_re_le_norm (segmentZeta s - (t : ℂ)))).1
      simp only [sub_re, ofReal_re] at hh
      linarith [ht.1]
    · apply hlocal (a := 1 / 8) (b := 1 / 4) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      intro t ht
      have hh := (abs_le.mp (abs_re_le_norm (segmentZeta s - (t : ℂ)))).2
      simp only [sub_re, ofReal_re] at hh
      linarith [ht.2]
  have h := rootSegmentIntegral_integrable hs
  have hre := Complex.reCLM.intervalIntegral_comp_comm h
  have him := Complex.imCLM.intervalIntegral_comp_comm h
  have he : (∫ t : ℝ in (0 : ℝ)..1, f t) =
      (rootSegmentIntegral s).re - (rootSegmentIntegral s).im := by
    change (∫ t : ℝ in (0 : ℝ)..1, f t) =
      Complex.reCLM (∫ t : ℝ in (0 : ℝ)..1, ↑(segmentWeight t) *
        sqrt (segmentZeta s - (t : ℂ))) -
      Complex.imCLM (∫ t : ℝ in (0 : ℝ)..1, ↑(segmentWeight t) *
        sqrt (segmentZeta s - (t : ℂ)))
    rw [← hre, ← him]
    change (∫ t : ℝ in (0 : ℝ)..1, f t) =
      (∫ t : ℝ in (0 : ℝ)..1, (↑(segmentWeight t) *
        sqrt (segmentZeta s - (t : ℂ))).re) -
      ∫ t : ℝ in (0 : ℝ)..1, (↑(segmentWeight t) *
        sqrt (segmentZeta s - (t : ℂ))).im
    rw [← intervalIntegral.integral_sub
      (show IntervalIntegrable (fun t => (↑(segmentWeight t) *
        sqrt (segmentZeta s - (t : ℂ))).re) volume 0 1 from ⟨h.1.re, h.2.re⟩)
      (show IntervalIntegrable (fun t => (↑(segmentWeight t) *
        sqrt (segmentZeta s - (t : ℂ))).im) volume 0 1 from ⟨h.1.im, h.2.im⟩)]
    apply intervalIntegral.integral_congr
    intro t _
    simp [f, mul_re, mul_im, mul_sub]
  rw [he] at hb
  have hr := (abs_le.mp (abs_re_le_norm (rootSegmentIntegral s))).2
  have hi := (abs_le.mp (abs_im_le_norm (rootSegmentIntegral s))).1
  linarith


/-- A quantitative bound for the actual root-segment expression. It becomes a
bound for the original period only after the contour comparison is proved. -/
theorem rootSegmentPeriod_norm_lower {s : ℂ} (hs : 0 < s.im) :
    (1 / 32 : ℝ) ≤ ‖rootSegmentPeriod s‖ := by
  have ha : 2 < ‖segmentScale s‖ := lt_of_lt_of_le (segmentScale_re hs)
    (le_trans (le_abs_self _) (abs_re_le_norm _))
  have hb := congrArg norm (lowerSqrt_square (segmentScale s))
  rw [norm_pow] at hb
  have hroot : 1 ≤ ‖sqrt (segmentScale s)‖ := by
    nlinarith [norm_nonneg (sqrt (segmentScale s))]
  have hcoef : 1 ≤ ‖-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)‖ := by
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    have hh := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg 3]
  have hp : 4 ≤ ‖-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)‖ * ‖segmentScale s‖ ^ 2 *
      ‖sqrt (segmentScale s)‖ := by
    have hh : 4 ≤ ‖segmentScale s‖ ^ 2 := by nlinarith
    have h1 := mul_le_mul hcoef hh (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg _)
    have h2 := mul_le_mul h1 hroot (by norm_num : (0 : ℝ) ≤ 1)
      (mul_nonneg (norm_nonneg _) (sq_nonneg _))
    norm_num at h2
    simpa only [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs] using h2
  unfold rootSegmentPeriod
  rw [norm_mul, norm_mul, norm_mul, norm_pow]
  have hi := rootSegmentIntegral_norm_lower hs
  have hh := mul_le_mul hp hi (by norm_num : (0 : ℝ) ≤ 1 / 128)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (norm_nonneg _))
  norm_num at hh
  simpa only [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs] using hh


/-- Quantitative nonvanishing for the original J on its original open domain. -/
theorem originalJ_norm_lower {s : ℂ} (hs : s ∈ note9FullDomain) :
    (1 / 32 : ℝ) ≤ ‖positiveNote9Period s‖ := by
  rw [originalJ_eq_rootSegment hs]
  exact rootSegmentPeriod_norm_lower hs.1

/-- The original closed domain, including both degenerate fibers and the outer
circle, uses the literal original J and its proved actual relative continuity. -/
theorem originalJ_norm_lower_closed {s : ℂ} (hs : s ∈ originalClosedDomain) :
    (1 / 32 : ℝ) ≤ ‖positiveNote9Period s‖ := by
  have hcl : s ∈ closure note9FullDomain := by rwa [originalClosedDomain_closure]
  have : NeBot (𝓝[note9FullDomain] s) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hc := ((originalJ_continuousOn_closed s hs).mono originalOpen_subset_closed).tendsto.norm
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact originalJ_norm_lower ht

theorem originalJ_ne_zero_closed {s : ℂ} (hs : s ∈ originalClosedDomain) :
    positiveNote9Period s ≠ 0 := by
  intro he
  have hh := originalJ_norm_lower_closed hs
  rw [he, norm_zero] at hh
  norm_num at hh

theorem originalJ_ne_zero {s : ℂ} (hs : s ∈ note9FullDomain) :
    positiveNote9Period s ≠ 0 := originalJ_ne_zero_closed (originalOpen_subset_closed hs)

/-- The paper's beta infimum is over the full closed upper disk. -/
def originalBeta : ℝ := sInf ((fun s => ‖positiveNote9Period s‖) '' originalClosedDomain)

theorem originalBeta_ge : (1 / 32 : ℝ) ≤ originalBeta := by
  have hn : ((fun s => ‖positiveNote9Period s‖) '' originalClosedDomain).Nonempty :=
    ⟨‖positiveNote9Period 0‖, 0, by norm_num [originalClosedDomain], rfl⟩
  exact le_csInf hn (fun y hy => by
    rcases hy with ⟨s, hs, rfl⟩
    exact originalJ_norm_lower_closed hs)

theorem originalBeta_pos : 0 < originalBeta :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 32) originalBeta_ge

end WP.Analysis.PainleveOriginalSchwarz
