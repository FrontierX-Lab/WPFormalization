import Papers.WP.Proof.Analysis.Painleve.CCH.ActualAngularCompactSupplier

/-! Middle inverse-model margins give geometric readiness for a genuine ordinary input state. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveAngularReturn
open Complex Set Filter Metric MeasureTheory
open PainleveMiddleClockPhase PainleveRealClockPhase PainleveGlobalSlowFlow PainleveClockDomain
open PainleveGlobalPeriods PainleveGlobalUnivalence PainleveUnboundedSchwarz PainleveSchwarzMiddle
open PainleveOriginalSchwarz PainleveCardano PainleveNote9FullDomain PainleveNativeElliptic
open PainleveOriginalBulkQ PainleveBulkSchwarzPhase PainleveBulkAdiabatic PainleveFiniteBulk
open PainleveCompactReturn PainleveNearZeroReturn PainlevePositivePrefix PainlevePositiveSuffix
open PainleveCriticalSegment PainleveNativeEnergy PainleveNativeActual PainleveOriginalContour
open PainleveInitialMatching PainleveEntranceSequence PainleveEntranceEnergy PainleveLogEntrance
open PainleveBorel
open scoped _root_.Topology

def middleAngle (δ : ℝ) : ℝ := min (δ / 642) (1 / 2)
def angularStateTolerance (δ : ℝ) : ℝ := min (δ / 2) (1 / 2)

lemma middleAngle_bounds {δ : ℝ} (hδ : 0 < δ) :
    0 < middleAngle δ ∧ middleAngle δ < 1 ∧ middleAngle δ * 642 ≤ δ := by
  have hp : 0 < middleAngle δ := lt_min (by positivity) (by norm_num)
  have h1 : middleAngle δ ≤ 1 / 2 := min_le_right _ _
  have hδ' : middleAngle δ ≤ δ / 642 := min_le_left _ _
  exact ⟨hp, by linarith, by linarith⟩

lemma bounded_negative_state_angle {δ : ℝ} (hδ : 0 < δ) {Z : ℂ}
    (hNorm : ‖Z‖ ≤ 320) (hIm : Z.im ≤ -δ) :
    δ ≤ ‖Z‖ ∧ Z.im ≤ -middleAngle δ * ‖Z‖ := by
  have hθ := middleAngle_bounds hδ
  have hAbs := (abs_le.mp (abs_im_le_norm Z)).1
  have hProd := mul_le_mul_of_nonneg_left hNorm hθ.1.le
  exact ⟨by linarith, by nlinarith⟩

/-- A real scale and an actual nearby point are used; no rotation of the PI solution occurs. -/
lemma nearby_scaled_state_angular {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {Z u : ℂ} (hNorm : ‖Z‖ ≤ 320) (hIm : Z.im ≤ -δ)
    (hNear : ‖u / (ρ : ℂ) - Z‖ ≤ angularStateTolerance δ) :
    ρ * δ / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 321 * ρ ∧ u.im ≤ -middleAngle δ * ‖u‖ := by
  have hTolδ : angularStateTolerance δ ≤ δ / 2 := min_le_left _ _
  have hTol1 : angularStateTolerance δ ≤ 1 / 2 := min_le_right _ _
  have hi := (abs_le.mp ((abs_im_le_norm (u / (ρ : ℂ) - Z)).trans hNear)).2
  have hn := norm_le_norm_add_norm_sub Z (u / (ρ : ℂ))
  rw [norm_sub_rev] at hn
  have hUi : (u / (ρ : ℂ)).im ≤ -δ / 2 := by
    rw [sub_im] at hi
    linarith
  have hUn : ‖u / (ρ : ℂ)‖ ≤ 321 := by linarith
  have hUl : δ / 2 ≤ ‖u / (ρ : ℂ)‖ := by
    have hh := (abs_le.mp (abs_im_le_norm (u / (ρ : ℂ)))).1
    linarith
  have hθ := middleAngle_bounds hδ
  have hAng : (u / (ρ : ℂ)).im ≤ -middleAngle δ * ‖u / (ρ : ℂ)‖ := by
    have hh := mul_le_mul_of_nonneg_left hUn hθ.1.le
    nlinarith
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ] at hUn hUl hAng
  rw [div_ofReal_im] at hAng
  refine ⟨?_, (div_le_iff₀ hρ).mp hUn, ?_⟩
  · have hh := (le_div_iff₀ hρ).mp hUl
    nlinarith
  · have hh := mul_le_mul_of_nonneg_right hAng hρ.le
    have hρ0 : ρ ≠ 0 := hρ.ne'
    field_simp [hρ0] at hh
    nlinarith

lemma rhoPeriodState_uniform_norm {ρ : ℝ} (hρ : 0 < ρ) {b w : ℂ}
    (hScale : ‖b‖ ≤ 2 * ρ) (hJ : ‖globalOriginalJ (upperEnergy b)‖ ≤ 5)
    (hw : w ∈ schwarzImage) : ‖rhoPeriodState ρ b w‖ ≤ 320 := by
  have hLow := globalOriginalJ_norm_lower (schwarzInverse_memH hw)
  have hDen : 0 < ρ * ‖globalOriginalJ (schwarzInverse w)‖ := by positivity
  have hNum : ‖actualQ b‖ ≤ 10 * ρ := by
    rw [actualQ, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_left hJ (norm_nonneg b)]
  rw [rhoPeriodState, norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  apply (div_le_iff₀ hDen).mpr
  nlinarith [mul_le_mul_of_nonneg_left hLow hρ.le]

/-- Compact inverse energies admit a genuine radius-five compact parameter neighborhood. -/
lemma inverse_compact_energy_neighborhood (L : Set ℂ)
    (hInvC : IsCompact (schwarzInverse '' L))
    (hInv : ∀ w ∈ L, schwarzInverse w ∈ compactReturnDomain) :
    ∃ e : ℝ, 0 < e ∧ ∃ K : Set ℂ, IsCompact K ∧ K ⊆ compactReturnDomain ∧
      ∀ w ∈ L, ∀ s : ℂ, ‖s - schwarzInverse w‖ ≤ e → s ∈ K := by
  have hOpen : IsOpen compactReturnDomain :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_norm continuous_const)
  have hSub : schwarzInverse '' L ⊆ compactReturnDomain := by
    rintro _ ⟨w, hw, rfl⟩
    exact hInv w hw
  obtain ⟨d, hd, hds⟩ := hInvC.exists_cthickening_subset_open hOpen hSub
  obtain ⟨r, hr, hrc⟩ := hInvC.exists_isCompact_cthickening
  let e := min d r
  have he : 0 < e := lt_min hd hr
  let K := cthickening e (schwarzInverse '' L)
  have hK : IsCompact K := hrc.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right _ _) _)
  have hKD : K ⊆ compactReturnDomain :=
    (cthickening_mono (min_le_left _ _) _).trans hds
  refine ⟨e, he, K, hK, hKD, ?_⟩
  intro w hw s hs
  exact mem_cthickening_of_dist_le s (schwarzInverse w) e (schwarzInverse '' L)
    (mem_image_of_mem _ hw) (by simpa only [dist_eq_norm] using hs)

/-- Readiness is conditional on a TRUE ordinary PI zero/branch at u, never on a model zero. -/
theorem exists_inverse_model_next_ready (L : Set ℂ)
    (hInvC : IsCompact (schwarzInverse '' L))
    (hInv : ∀ w ∈ L, schwarzInverse w ∈ compactReturnDomain) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∃ (K : Set ℂ) (T R C V : ℝ) (next : ℂ → ℂ),
      IsCompact K ∧ K ⊆ compactReturnDomain ∧ 1 ≤ T ∧ 0 < R ∧ 0 < C ∧ 0 < V ∧
      (∀ w ∈ L, schwarzInverse w ∈ K) ∧
      ∀ ρ : ℝ, 0 < ρ → 2 * angularThreshold T R (middleAngle δ) / δ ≤ ρ →
        ∀ w ∈ L, ∀ Z : ℂ, ‖Z‖ ≤ 320 → Z.im ≤ -δ →
          ∀ u : ℂ, OrdinaryUpperEntrance u → ‖upperEnergy u - schwarzInverse w‖ ≤ e →
            ‖u / (ρ : ℂ) - Z‖ ≤ angularStateTolerance δ →
            ActualCompactStep C u (next u) ∧ ‖next u - u‖ ≤ V ∧
              ‖upperEnergy (next u) - upperEnergy u‖ ≤ V / ‖u‖ := by
  obtain ⟨e, he, K, hK, hKD, hNear⟩ := inverse_compact_energy_neighborhood L hInvC hInv
  obtain ⟨a, M, R, T, C, V, next, _ha, hM, hR, hT, hC, hV, hs, _hback⟩ :=
    exists_actual_angular_compact_next K hK hKD
  have hθ := middleAngle_bounds hδ
  refine ⟨e, he, K, T, R, C, V, next, hK, hKD, hT, by rw [hR]; positivity, hC, hV,
    fun w hw => hNear w hw _ (by simpa using he.le), ?_⟩
  intro ρ hρ hThreshold w hw Z hNorm hIm u hOrd hE hX
  have hGeo := nearby_scaled_state_angular hδ hρ hNorm hIm hX
  have hLarge : angularThreshold T R (middleAngle δ) ≤ ‖u‖ := by
    have hh := (div_le_iff₀ hδ).mp hThreshold
    nlinarith [hGeo.1]
  obtain ⟨f, _hf, _he, hstep, _hfirst, _hpath, hdisp, hEnergy⟩ :=
    hs _ hθ.1 hθ.2.1 u (hNear w hw _ hE) hLarge hGeo.2.2 hOrd
  exact ⟨hstep, hdisp, hEnergy⟩

/-- The same original tuple gives geometric and conditional-next readiness, not model PI zeros. -/
theorem exists_original_middle_angular_readiness :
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
        ∃ δ e : ℝ, 0 < δ ∧ 0 < e ∧ 0 < middleAngle δ ∧ middleAngle δ < 1 ∧
          ∃ (K₁ : Set ℂ) (T₁ R₁ C₁ V₁ : ℝ) (next₁ : ℂ → ℂ),
            IsCompact K₁ ∧ K₁ ⊆ compactReturnDomain ∧ 1 ≤ T₁ ∧ 0 < R₁ ∧ 0 < C₁ ∧ 0 < V₁ ∧
            ∀ᶠ n in atTop, ∀ t ∈ Icc η (1 - η),
              schwarzInverse (firstReturnClock x p c q n t) ∈ K₁ ∧
              δ ≤ ‖rhoPeriodState ‖originalBulkPoint ζ x p c q τ n‖
                (firstReturnPoint x p c q n) (firstReturnClock x p c q n t)‖ ∧
              ‖rhoPeriodState ‖originalBulkPoint ζ x p c q τ n‖
                (firstReturnPoint x p c q n) (firstReturnClock x p c q n t)‖ ≤ 320 ∧
              (rhoPeriodState ‖originalBulkPoint ζ x p c q τ n‖
                (firstReturnPoint x p c q n) (firstReturnClock x p c q n t)).im ≤
                  -middleAngle δ * ‖rhoPeriodState ‖originalBulkPoint ζ x p c q τ n‖
                    (firstReturnPoint x p c q n) (firstReturnClock x p c q n t)‖ ∧
              ∀ u : ℂ, OrdinaryUpperEntrance u →
                ‖upperEnergy u - schwarzInverse (firstReturnClock x p c q n t)‖ ≤ e →
                ‖u / (‖originalBulkPoint ζ x p c q τ n‖ : ℂ) -
                  rhoPeriodState ‖originalBulkPoint ζ x p c q τ n‖
                    (firstReturnPoint x p c q n) (firstReturnClock x p c q n t)‖ ≤
                      angularStateTolerance δ →
                ActualCompactStep C₁ u (next₁ u) ∧ ‖next₁ u - u‖ ≤ V₁ ∧
                  ‖upperEnergy (next₁ u) - upperEnergy u‖ ≤ V₁ / ‖u‖) := by
  obtain ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase, hFirstDir, hBulkDir, hMiddle⟩ :=
    exists_original_middle_negative_phase
  have hcy := hparent.mono (fun _ hn => hn.1)
  have hJbound : ∀ᶠ n in atTop,
      ‖globalOriginalJ (upperEnergy (firstReturnPoint x p c q n))‖ ≤ 5 :=
    ((matched_first_period_limit hm p c q hcy).norm.eventually_lt_const
      (by norm_num : ‖(-24 / 5 : ℂ)‖ < 5)).mono (fun _ hn => hn.le)
  refine ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase, hFirstDir, hBulkDir, ?_⟩
  intro η hη hηhalf
  obtain ⟨ε, c₀, γ, _hε, _hc₀, hγ, L, _hLc, hLD, hInvC, hInv, _hPhase, hPath⟩ :=
    hMiddle η hη hηhalf
  let δ := γ / 64
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hInv' : ∀ v ∈ L, schwarzInverse v ∈ compactReturnDomain :=
    fun v hv => ⟨(hInv v hv).1.1, (hInv v hv).2.1⟩
  obtain ⟨e, he, K₁, T₁, R₁, C₁, V₁, next₁, hK₁, hKD, hT₁, hR₁, hC₁, hV₁, hSM, hReady⟩ :=
    exists_inverse_model_next_ready L hInvC hInv' hδ
  have hθ := middleAngle_bounds hδ
  refine ⟨δ, e, hδ, he, hθ.1, hθ.2.1, K₁, T₁, R₁, C₁, V₁, next₁,
    hK₁, hKD, hT₁, hR₁, hC₁, hV₁, ?_⟩
  filter_upwards [hPath, hparent, hJbound, hNorm.eventually_gt_atTop 0,
    hNorm.eventually_ge_atTop (2 * angularThreshold T₁ R₁ (middleAngle δ) / δ)]
    with n hn hpn hJn hρ hLarge
  intro t ht
  have hp := hn t ht
  have hExit := (exit_norm_bounds hpn.2.2.1 (le_refl (τ n))).1
  have hScale : ‖firstReturnPoint x p c q n‖ ≤ 2 * ‖originalBulkPoint ζ x p c q τ n‖ := by
    change ‖firstReturnPoint x p c q n‖ / 2 ≤ ‖originalBulkPoint ζ x p c q τ n‖ at hExit
    linarith
  have hZnorm := rhoPeriodState_uniform_norm hρ hScale hJn (hLD hp.1)
  have hZim : (rhoPeriodState ‖originalBulkPoint ζ x p c q τ n‖ (firstReturnPoint x p c q n)
      (firstReturnClock x p c q n t)).im ≤ -δ := hp.2
  have hZangle := bounded_negative_state_angle hδ hZnorm hZim
  refine ⟨hSM _ hp.1, hZangle.1, hZnorm, hZangle.2, ?_⟩
  exact hReady _ hρ hLarge _ hp.1 _ hZnorm hZim

end WP.Analysis.PainleveAngularReturn
