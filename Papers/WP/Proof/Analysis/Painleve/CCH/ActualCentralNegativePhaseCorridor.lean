import Papers.WP.Proof.Analysis.Painleve.CCH.ActualSchwarzReflectionAxisPhase

/-! A derived central clock corridor has a genuine negative period and inverse-flow phase. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveRealClockPhase
open Complex Set Filter Metric MeasureTheory
open PainleveGlobalSlowFlow PainleveClockDomain PainleveGlobalPeriods PainleveGlobalUnivalence
open PainleveUnboundedSchwarz PainleveSchwarzMiddle PainleveOriginalSchwarz PainleveCardano
open PainleveNote9FullDomain PainleveNativeElliptic PainleveRadiusFive
open scoped _root_.Topology

def centralPhaseState (u w : ℂ) : ℂ := u / globalOriginalJ (schwarzInverse w)

lemma midpoint_unit_phase_negative : (centralPhaseState I (1 / 2)).im < 0 := by
  have hD : (1 / 2 : ℂ) ∈ schwarzImage := by
    have hh := actual_real_clock_mem_image (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    norm_num only [ofReal_div, ofReal_ofNat] at hh
    exact hh
  have hn := normSq_pos.mpr (globalOriginalJ_ne_zero (schwarzInverse_memH hD))
  have he : (centralPhaseState I (1 / 2)).im =
      (globalOriginalJ (schwarzInverse (1 / 2))).re /
        normSq (globalOriginalJ (schwarzInverse (1 / 2))) := by
    simp [centralPhaseState, div_im]
  rw [he]
  exact div_neg_of_neg_of_pos actual_inverse_midpoint_negative_phase.1 hn

lemma centralPhaseState_continuousAt {w u : ℂ} (hw : w ∈ schwarzImage) :
    ContinuousAt (fun z : ℂ × ℂ => centralPhaseState z.2 z.1) (w, u) := by
  have hInv : ContinuousAt schwarzInverse w :=
    schwarzInverse_continuousOn.continuousAt (schwarzImage_isOpen.mem_nhds hw)
  have hJ0 : ContinuousAt globalOriginalJ (schwarzInverse w) :=
    (globalOriginalJ_analytic _ (schwarzInverse_memH hw)).continuousAt
  have hJ : ContinuousAt (fun v : ℂ => globalOriginalJ (schwarzInverse v)) w := hJ0.comp hInv
  have hF : ContinuousAt (fun z : ℂ × ℂ => z.1) (w, u) := continuous_fst.continuousAt
  have hS : ContinuousAt (fun z : ℂ × ℂ => z.2) (w, u) := continuous_snd.continuousAt
  change ContinuousAt (fun z : ℂ × ℂ => z.2 / globalOriginalJ (schwarzInverse z.1)) (w, u)
  have hJP := hJ.comp hF
  exact hS.div hJP (globalOriginalJ_ne_zero (schwarzInverse_memH hw))

/-- The nonzero interval and both negative margins are produced from actual phase geometry.
No desired phase, image membership, or tube is an input. -/
theorem exists_central_negative_phase_corridor :
    ∃ r c γ : ℝ, 0 < r ∧ r < 1 / 4 ∧ 0 < c ∧ 0 < γ ∧
      ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧
      (∀ t ∈ Icc (1 / 2 - r / 2) (1 / 2 + r / 2), ∀ w : ℂ,
        ‖w - (t : ℂ)‖ ≤ r / 2 → w ∈ L) ∧
      IsCompact (schwarzInverse '' L) ∧
      ∀ w ∈ L, schwarzInverse w ∈ note9FullDomain ∧ ‖schwarzInverse w‖ < 5 ∧
        (globalOriginalJ (schwarzInverse w)).re ≤ -c ∧
        ∀ u : ℂ, ‖u - I‖ ≤ r → (centralPhaseState u w).im ≤ -γ := by
  have hD : (1 / 2 : ℂ) ∈ schwarzImage := by
    have hh := actual_real_clock_mem_image (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    norm_num only [ofReal_div, ofReal_ofNat] at hh
    exact hh
  have hInv := schwarzInverse_continuousOn.continuousAt (schwarzImage_isOpen.mem_nhds hD)
  have hJ := (globalOriginalJ_analytic _ (schwarzInverse_memH hD)).continuousAt.comp hInv
  let c := -(globalOriginalJ (schwarzInverse (1 / 2))).re / 2
  let γ := -(centralPhaseState I (1 / 2)).im / 2
  have hc : 0 < c := by dsimp [c]; linarith [actual_inverse_midpoint_negative_phase.1]
  have hγ : 0 < γ := by dsimp [γ]; linarith [midpoint_unit_phase_negative]
  have hRe : ∀ᶠ w in 𝓝 (1 / 2 : ℂ),
      (globalOriginalJ (schwarzInverse w)).re < -c := by
    have ht : Tendsto (fun w => (globalOriginalJ (schwarzInverse w)).re)
        (𝓝 (1 / 2 : ℂ)) (𝓝 (globalOriginalJ (schwarzInverse (1 / 2))).re) :=
      Complex.continuous_re.continuousAt.comp hJ
    exact ht.eventually
      (gt_mem_nhds (by dsimp [c]; linarith [actual_inverse_midpoint_negative_phase.1]))
  have hDmem : ∀ᶠ w in 𝓝 (1 / 2 : ℂ), w ∈ schwarzImage :=
    schwarzImage_isOpen.mem_nhds hD
  obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.mp (hDmem.and hRe)
  have hPhi : ∀ᶠ z : ℂ × ℂ in 𝓝 ((1 / 2 : ℂ), I),
      (centralPhaseState z.2 z.1).im < -γ := by
    have ht : Tendsto (fun z : ℂ × ℂ => (centralPhaseState z.2 z.1).im)
        (𝓝 ((1 / 2 : ℂ), I)) (𝓝 (centralPhaseState I (1 / 2)).im) :=
      Complex.continuous_im.continuousAt.comp (centralPhaseState_continuousAt (u := I) hD)
    exact ht.eventually (gt_mem_nhds (by dsimp [γ]; linarith [midpoint_unit_phase_negative]))
  obtain ⟨e, he, heb⟩ := Metric.mem_nhds_iff.mp hPhi
  let r := min (d / 2) (min (e / 2) (1 / 8))
  have hr : 0 < r := lt_min (half_pos hd) (lt_min (half_pos he) (by norm_num))
  have hrd : r < d := (min_le_left _ _).trans_lt (by linarith)
  have hre : r < e := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hr8 : r ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let L := closedBall (1 / 2 : ℂ) r
  have hLD : L ⊆ schwarzImage := fun w hw => (hdb
    (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt hrd))).1
  refine ⟨r, c, γ, hr, by linarith, hc, hγ, L, isCompact_closedBall _ _, hLD,
    ?_, ?_, ?_⟩
  · intro t ht w hw
    have ht' : |t - 1 / 2| ≤ r / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have heq : ((t : ℂ) - 1 / 2) = ((t - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    calc
      ‖w - 1 / 2‖ ≤ ‖w - (t : ℂ)‖ + ‖(t : ℂ) - 1 / 2‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (w - (t : ℂ)) ((t : ℂ) - 1 / 2)
      _ ≤ r := by rw [heq, norm_real, Real.norm_eq_abs]; linarith
  · exact (isCompact_closedBall _ _).image_of_continuousOn
      (schwarzInverse_continuousOn.mono hLD)
  · intro w hw
    have hwD := hLD hw
    have hJre := (hdb (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt hrd))).2.le
    have hwim : |w.im| ≤ r := by
      have hwn : ‖w - 1 / 2‖ ≤ r := by simpa only [dist_eq_norm] using mem_closedBall.mp hw
      have hh := (abs_im_le_norm (w - 1 / 2)).trans hwn
      simpa using hh
    have hs := schwarzInverse_memH hwD
    have hs5 : ‖schwarzInverse w‖ < 5 := by
      apply actual_schwarz_strip_radius hs
      rw [schwarzInverse_right hwD]
      linarith [(abs_le.mp hwim).1]
    refine ⟨⟨hs, by linarith⟩, hs5, hJre, ?_⟩
    intro u hu
    have hdist : dist (w, u) ((1 / 2 : ℂ), I) < e := by
      rw [Prod.dist_eq]
      exact max_lt ((mem_closedBall.mp hw).trans_lt hre)
        (by simpa only [dist_eq_norm] using hu.trans_lt hre)
    exact (heb (mem_ball.mpr hdist)).le

end WP.Analysis.PainleveRealClockPhase
