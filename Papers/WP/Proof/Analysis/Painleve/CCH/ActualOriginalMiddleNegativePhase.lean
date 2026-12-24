import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalHatHalfPlanePhase

/-! Every fixed real middle interval has a true negative phase corridor for the same tuple. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveMiddleClockPhase
open Complex Set Filter Metric MeasureTheory
open PainleveRealClockPhase PainleveGlobalSlowFlow PainleveClockDomain PainleveGlobalPeriods
open PainleveGlobalUnivalence PainleveUnboundedSchwarz PainleveSchwarzMiddle PainleveOriginalSchwarz
open PainleveCardano PainleveNote9FullDomain PainleveNativeElliptic PainleveOriginalBulkQ
open PainleveBulkSchwarzPhase PainleveBulkAdiabatic PainleveFiniteBulk PainleveCompactReturn
open PainleveNearZeroReturn PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveInitialMatching PainleveEntranceSequence PainleveEntranceEnergy PainleveLogEntrance
open PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour PainleveRadiusFive
open scoped _root_.Topology

/-- A sign of J on the true inverse real path, not a false sign assertion on all H. -/
theorem actual_inverse_real_period_negative {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (globalOriginalJ (schwarzInverse (t : ℂ))).re < 0 := by
  have hD := actual_real_clock_mem_image ht
  have hs := schwarzInverse_memH hD
  have hk := schwarzInverse_right hD
  change globalOriginalHat (schwarzInverse (t : ℂ)) /
    globalOriginalJ (schwarzInverse (t : ℂ)) = (t : ℂ) at hk
  have he := (div_eq_iff (globalOriginalJ_ne_zero hs)).mp hk
  have hH := globalOriginalHat_re_negative hs
  rw [he, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hH
  by_contra! hJ
  exact (not_lt_of_ge (mul_nonneg ht.1.le hJ)) hH

lemma actual_inverse_real_unit_phase_negative {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (centralPhaseState I (t : ℂ)).im < 0 := by
  have hn := normSq_pos.mpr
    (globalOriginalJ_ne_zero (schwarzInverse_memH (actual_real_clock_mem_image ht)))
  have he : (centralPhaseState I (t : ℂ)).im =
      (globalOriginalJ (schwarzInverse (t : ℂ))).re /
        normSq (globalOriginalJ (schwarzInverse (t : ℂ))) := by
    simp [centralPhaseState, div_im]
  rw [he]
  exact div_neg_of_neg_of_pos (actual_inverse_real_period_negative ht) hn

lemma inverseJ_continuousOn :
    ContinuousOn (fun w => globalOriginalJ (schwarzInverse w)) schwarzImage := by
  apply globalOriginalJ_analytic.continuousOn.comp schwarzInverse_continuousOn
  exact fun _ hw => schwarzInverse_memH hw

def negativePhasePairDomain : Set (ℂ × ℂ) :=
  {z | z.1 ∈ schwarzImage ∧ (globalOriginalJ (schwarzInverse z.1)).re < 0 ∧
    (centralPhaseState z.2 z.1).im < 0}

lemma negativePhasePairDomain_isOpen : IsOpen negativePhasePairDomain := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hF : ContinuousAt (fun v : ℂ × ℂ => v.1) z := continuous_fst.continuousAt
  have hJ := (inverseJ_continuousOn.continuousAt (schwarzImage_isOpen.mem_nhds hz.1)).comp hF
  have hRe : Tendsto (fun v : ℂ × ℂ => (globalOriginalJ (schwarzInverse v.1)).re)
      (𝓝 z) (𝓝 (globalOriginalJ (schwarzInverse z.1)).re) :=
    Complex.continuous_re.continuousAt.comp hJ
  have hPhi : Tendsto (fun v : ℂ × ℂ => (centralPhaseState v.2 v.1).im)
      (𝓝 z) (𝓝 (centralPhaseState z.2 z.1).im) :=
    Complex.continuous_im.continuousAt.comp (centralPhaseState_continuousAt hz.1)
  have hD : ∀ᶠ v : ℂ × ℂ in 𝓝 z, v.1 ∈ schwarzImage :=
    (schwarzImage_isOpen.preimage continuous_fst).mem_nhds hz.1
  exact hD.and ((hRe.eventually (gt_mem_nhds hz.2.1)).and
    (hPhi.eventually (gt_mem_nhds hz.2.2)))

/-- Both uniform negative margins and the perturbation tube are constructed for each fixed eta. -/
theorem exists_middle_negative_phase_corridor {η : ℝ} (hη : 0 < η) (_hηhalf : η < 1 / 2) :
    ∃ ε c γ : ℝ, 0 < ε ∧ 0 < c ∧ 0 < γ ∧
      ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧
      (∀ t ∈ Icc η (1 - η), ∀ w : ℂ, ‖w - (t : ℂ)‖ ≤ ε → w ∈ L) ∧
      IsCompact (schwarzInverse '' L) ∧
      (∀ w ∈ L, schwarzInverse w ∈ note9FullDomain ∧ ‖schwarzInverse w‖ < 5 ∧
        (globalOriginalJ (schwarzInverse w)).re ≤ -c) ∧
      ∀ w ∈ L, ∀ u : ℂ, ‖u - I‖ ≤ ε → (centralPhaseState u w).im ≤ -γ := by
  let K := realClockSegment η
  have hK : IsCompact K := realClockSegment_compact η
  have hKP : K ×ˢ ({I} : Set ℂ) ⊆ negativePhasePairDomain := by
    rintro ⟨w, u⟩ ⟨⟨t, ht, rfl⟩, hu⟩
    have hti : t ∈ Ioo (0 : ℝ) 1 := ⟨hη.trans_le ht.1, by linarith [ht.2]⟩
    have heu : u = I := hu
    rw [heu]
    exact ⟨actual_real_clock_mem_image hti, actual_inverse_real_period_negative hti,
      actual_inverse_real_unit_phase_negative hti⟩
  obtain ⟨δ, hδ, hTube⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open
    negativePhasePairDomain_isOpen hKP
  let ε := min δ (1 / 5)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε5 : ε ≤ 1 / 5 := min_le_right _ _
  let L := (fun z : ℂ × ℂ => z.1 + z.2) '' (K ×ˢ closedBall (0 : ℂ) ε)
  have hLc : IsCompact L := (hK.prod (isCompact_closedBall _ _)).image
    (continuous_fst.add continuous_snd)
  have hGood : ∀ w ∈ L, ∀ u ∈ closedBall I ε, (w, u) ∈ negativePhasePairDomain := by
    rintro _ ⟨⟨v, d⟩, ⟨hv, hd⟩, rfl⟩ u hu
    apply hTube
    apply mem_cthickening_of_dist_le (v + d, u) (v, I) δ (K ×ˢ {I}) ⟨hv, rfl⟩
    rw [Prod.dist_eq]
    apply max_le
    · simpa only [dist_eq_norm, add_sub_cancel_left, dist_zero_right, sub_zero] using
        (mem_closedBall.mp hd).trans hεδ
    · exact (mem_closedBall.mp hu).trans hεδ
  have hI : I ∈ closedBall I ε := mem_closedBall.mpr (by simpa using hε.le)
  have hLD : L ⊆ schwarzImage := fun w hw => (hGood w hw I hI).1
  have hReCont : ContinuousOn (fun w => -(globalOriginalJ (schwarzInverse w)).re) L :=
    (Complex.continuous_re.comp_continuousOn (inverseJ_continuousOn.mono hLD)).neg
  obtain ⟨c, hc, hcb⟩ := hLc.exists_forall_le' hReCont
    (fun w hw => neg_pos.mpr (hGood w hw I hI).2.1)
  have hPhiCont : ContinuousOn (fun z : ℂ × ℂ => -(centralPhaseState z.2 z.1).im)
      (L ×ˢ closedBall I ε) := by
    intro z hz
    exact (Complex.continuous_im.continuousAt.comp
      (centralPhaseState_continuousAt (hLD hz.1))).neg.continuousWithinAt
  obtain ⟨γ, hγ, hγb⟩ := (hLc.prod (isCompact_closedBall I ε)).exists_forall_le' hPhiCont
    (fun z hz => neg_pos.mpr (hGood z.1 hz.1 z.2 hz.2).2.2)
  refine ⟨ε, c, γ, hε, hc, hγ, L, hLc, hLD, ?_, ?_, ?_, ?_⟩
  · intro t ht w hw
    refine ⟨((t : ℂ), w - (t : ℂ)), ⟨⟨t, ht, rfl⟩, ?_⟩, by simp⟩
    exact mem_closedBall.mpr (by simpa only [dist_zero_right] using hw)
  · exact hLc.image_of_continuousOn (schwarzInverse_continuousOn.mono hLD)
  · intro w hw
    have hs := schwarzInverse_memH (hLD hw)
    have hwim : |w.im| ≤ 1 / 5 := by
      obtain ⟨⟨v, d⟩, ⟨⟨t, ht, hv⟩, hd⟩, he⟩ := hw
      have hd' : ‖d‖ ≤ ε := by simpa only [dist_zero_right] using mem_closedBall.mp hd
      change v + d = w at he
      change (t : ℂ) = v at hv
      rw [← he, ← hv]
      simpa using (abs_im_le_norm d).trans (hd'.trans hε5)
    have hs5 : ‖schwarzInverse w‖ < 5 := by
      apply actual_schwarz_strip_radius hs
      rw [schwarzInverse_right (hLD hw)]
      linarith [(abs_le.mp hwim).1]
    exact ⟨⟨hs, by linarith⟩, hs5, by linarith [hcb w hw]⟩
  · intro w hw u hu
    have hmem : (w, u) ∈ L ×ˢ closedBall I ε :=
      ⟨hw, mem_closedBall.mpr (by simpa only [dist_eq_norm] using hu)⟩
    linarith [hγb (w, u) hmem]

/-- This is the full previously open uniform real-middle period-phase target. -/
theorem actual_inverse_middle_period_margin {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc η (1 - η),
      (globalOriginalJ (schwarzInverse (t : ℂ))).re ≤ -c := by
  obtain ⟨ε, c, γ, hε, hc, _hγ, L, _hLc, _hLD, hTube, _hInvC, hInv, _hPhase⟩ :=
    exists_middle_negative_phase_corridor hη hηhalf
  refine ⟨c, hc, ?_⟩
  intro t ht
  exact (hInv _ (hTube t ht (t : ℂ) (by simpa using hε.le))).2.2

/-- The first-return clock and old bulk rho consume the derived full-middle phase corridor. -/
theorem matched_first_middle_phase {w x : ℕ → ℂ} {N₀ : ℕ}
    (hm : HasOriginalMatchingData w x N₀)
    (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace)
    (hcy : ∀ᶠ n in atTop,
      IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n))
    (ρ : ℕ → ℝ)
    (hScale : ∀ᶠ n in atTop, 0 < ρ n ∧ ρ n ≤ 2 * ‖firstReturnPoint x p c q n‖ ∧
      upperEnergy (firstReturnPoint x p c q n) ∈ upperParameterDomain)
    {η : ℝ} (hη : 0 < η) (hηhalf : η < 1 / 2) :
    ∃ ε c₀ γ : ℝ, 0 < ε ∧ 0 < c₀ ∧ 0 < γ ∧
      ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧ IsCompact (schwarzInverse '' L) ∧
      (∀ v ∈ L, schwarzInverse v ∈ note9FullDomain ∧ ‖schwarzInverse v‖ < 5 ∧
        (globalOriginalJ (schwarzInverse v)).re ≤ -c₀) ∧
      (∀ v ∈ L, ∀ u : ℂ, ‖u - I‖ ≤ ε → (centralPhaseState u v).im ≤ -γ) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc η (1 - η), firstReturnClock x p c q n t ∈ L ∧
        (rhoPeriodState (ρ n) (firstReturnPoint x p c q n)
          (firstReturnClock x p c q n t)).im ≤ -(γ / 64) := by
  obtain ⟨ε, c₀, γ, hε, hc₀, hγ, L, hLc, hLD, hTube, hInvC, hInv, hPhase⟩ :=
    exists_middle_negative_phase_corridor hη hηhalf
  have hDir := Q_direction_of_original_limits (matched_first_Q_ratio hm p c q hcy)
    (matched_original_inverse_direction hm p c q hcy)
  have hA := matched_first_schwarz_zero hm p c q hcy
  have hV := frequency_scale_of_Q_ratio (matched_first_Q_ratio hm p c q hcy)
    (matched_original_inverse_direction hm p c q hcy)
  have hErr : Tendsto (fun n => ‖globalOriginalSchwarz
      (upperEnergy (firstReturnPoint x p c q n))‖ +
      ‖originalFrequencyScale (x n) (firstReturnPoint x p c q n) - 1‖) atTop (𝓝 0) := by
    simpa only [norm_zero, sub_self, add_zero] using
      hA.norm.add (hV.sub_const 1).norm
  have hDirErr : Tendsto (fun n => ‖normalizedQDirection (firstReturnPoint x p c q n) - I‖)
      atTop (𝓝 0) := by simpa only [sub_self, norm_zero] using (hDir.sub_const I).norm
  refine ⟨ε, c₀, γ, hε, hc₀, hγ, L, hLc, hLD, hInvC, hInv, hPhase, ?_⟩
  filter_upwards [hScale, hErr.eventually_le_const hε, hDirErr.eventually_le_const hε]
    with n hn hEn hDn
  intro t ht
  have hPath := hTube t ht (firstReturnClock x p c q n t)
    ((affine_clock_uniform_error hη ht _ _).trans hEn)
  have hb : firstReturnPoint x p c q n ≠ 0 := by
    intro he
    rw [he, norm_zero, mul_zero] at hn
    linarith [hn.1, hn.2.1]
  exact ⟨hPath, rhoPeriodState_negative hn.1 hγ hb hn.2.2 hn.2.1 (hPhase _ hPath _ hDn)⟩

/-- One original tuple gives every fixed middle negative-Z inverse corridor at the old bulk rho.
This does not assert that its actual ordinary returns have already traversed those corridors. -/
theorem exists_original_middle_negative_phase :
    ∃ (ζ R a C K B P : ℝ) (w x : ℕ → ℂ) (N₀ : ℕ)
      (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace)
      (q : ℕ → Fin 3 → PrefixSpace) (τ : ℕ → ℕ) (next : ℂ → ℂ) (f : ℕ → PrefixSpace),
      0 < ζ ∧ ζ ≤ 1 / 16 ∧ 0 < R ∧ 0 < a ∧ 0 < C ∧ 0 < K ∧ 0 < B ∧ 0 < P ∧
      IsCompact (fixedBulkCompact ζ) ∧ fixedBulkCompact ζ ⊆ compactReturnDomain ∧
      HasOriginalMatchingData w x N₀ ∧
      (∀ n : ℕ, ¬BulkInitialBudget ζ R (firstReturnPoint x p c q n) → τ n = 0) ∧
      (∀ᶠ n : ℕ in atTop,
        IsActualSevenPieceCycle (x n) (upperEnergy (x n)) (p n) (c n) (q n) ∧
        BulkInitialBudget ζ R (firstReturnPoint x p c q n) ∧
        IsActualFiniteBulkExit ζ (firstReturnPoint x p c q n) (τ n) ∧ 2 ≤ 1 + τ n ∧
        IsActualAdiabaticBlock ζ a C K B next (originalBulkPoint ζ x p c q τ n) (f n)) ∧
      Tendsto (fun n => ‖originalBulkPoint ζ x p c q τ n‖) atTop atTop ∧
      Tendsto (fun n => (originalBulkPoint ζ x p c q τ n).im) atTop atBot ∧
      Tendsto (fun n => bulkCenteredEnergyDefect ζ (firstReturnPoint x p c q n) (τ n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => macroCount a ‖originalBulkPoint ζ x p c q τ n‖) atTop atTop ∧
      Tendsto (fun n => (macroCount a ‖originalBulkPoint ζ x p c q τ n‖ : ℝ) /
        ‖originalBulkPoint ζ x p c q τ n‖) atTop (𝓝 a) ∧
      Tendsto (fun n => correctedCompactQ (compactOrbit next (originalBulkPoint ζ x p c q τ n))
        (macroCount a ‖originalBulkPoint ζ x p c q τ n‖) -
          correctedCompactQ (compactOrbit next (originalBulkPoint ζ x p c q τ n)) 0)
        atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
        ‖actualBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) k‖ ≤
          P / ‖originalBulkPoint ζ x p c q τ n‖) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
          ‖actualBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) k‖ < ε) ∧
      Tendsto (fun n => actualQ (originalBulkPoint ζ x p c q τ n) / x n)
        atTop (𝓝 (-24 / 5 : ℂ)) ∧
      Tendsto (fun n => actualBulkFrequency (originalBulkPoint ζ x p c q τ n) /
        originalEpsilon0 (x n)) atTop (𝓝 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
          ‖originalBulkSchwarzPhaseError next (originalBulkPoint ζ x p c q τ n) (x n) k‖ < ε) ∧
      Tendsto (fun n => normalizedQDirection (firstReturnPoint x p c q n)) atTop (𝓝 I) ∧
      Tendsto (fun n => normalizedQDirection (originalBulkPoint ζ x p c q τ n))
        atTop (𝓝 I) ∧
      (∀ η : ℝ, 0 < η → η < 1 / 2 →
        ∃ ε c₀ γ : ℝ, 0 < ε ∧ 0 < c₀ ∧ 0 < γ ∧
          ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧ IsCompact (schwarzInverse '' L) ∧
          (∀ v ∈ L, schwarzInverse v ∈ note9FullDomain ∧ ‖schwarzInverse v‖ < 5 ∧
            (globalOriginalJ (schwarzInverse v)).re ≤ -c₀) ∧
          (∀ v ∈ L, ∀ u : ℂ, ‖u - I‖ ≤ ε → (centralPhaseState u v).im ≤ -γ) ∧
          ∀ᶠ n in atTop, ∀ t ∈ Icc η (1 - η), firstReturnClock x p c q n t ∈ L ∧
            (rhoPeriodState ‖originalBulkPoint ζ x p c q τ n‖ (firstReturnPoint x p c q n)
              (firstReturnClock x p c q n t)).im ≤ -(γ / 64)) := by
  obtain ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase⟩ := exists_original_bulk_epsilon_phase_block
  have hcy := hparent.mono (fun _ hn => hn.1)
  have hDir := matched_original_inverse_direction hm p c q hcy
  have hFirstDir := Q_direction_of_original_limits (matched_first_Q_ratio hm p c q hcy) hDir
  have hBulkDir := Q_direction_of_original_limits hOriginalQ hDir
  have hScale : ∀ᶠ n in atTop,
      0 < ‖originalBulkPoint ζ x p c q τ n‖ ∧
      ‖originalBulkPoint ζ x p c q τ n‖ ≤ 2 * ‖firstReturnPoint x p c q n‖ ∧
      upperEnergy (firstReturnPoint x p c q n) ∈ upperParameterDomain := by
    filter_upwards [hparent, hNorm.eventually_gt_atTop 0] with n hn hρ
    have hBudget := hn.2.1
    have hExit := hn.2.2.1
    have hUpper := hExit.2.2.2.2.2.2.2.1
    have hs : 0 < (upperEnergy (firstReturnPoint x p c q n)).im := by
      have hh := hBudget.2.2.2.2.2.1
      by_contra! hp
      have hnon := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (firstReturnPoint x p c q n)) hp
      change 3 ≤ ‖firstReturnPoint x p c q n‖ *
        (upperEnergy (firstReturnPoint x p c q n)).im at hh
      linarith
    exact ⟨hρ, hUpper, hs⟩
  refine ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase, hFirstDir, hBulkDir, ?_⟩
  intro η hη hηhalf
  exact matched_first_middle_phase hm p c q hcy
    (fun n => ‖originalBulkPoint ζ x p c q τ n‖) hScale hη hηhalf


end WP.Analysis.PainleveMiddleClockPhase
