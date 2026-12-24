import Papers.WP.Proof.Analysis.Painleve.CCH.ActualFiniteSchwarzFlowTube

/-! The actual original block shadows the inverse flow, whose clock extends beyond that block.
This does not assert longer ordinary-return continuation without its additional guard proof. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveGlobalSlowFlow
open Complex Set Filter Metric MeasureTheory
open PainleveGlobalPeriods PainleveGlobalUnivalence PainleveUnboundedSchwarz
open PainleveCardano PainleveNote9FullDomain PainleveOriginalSchwarz
open PainleveBulkAdiabatic PainleveBulkSchwarzPhase PainleveOriginalBulkQ
open PainleveFiniteBulk PainlevePositivePrefix PainleveNativeElliptic PainleveCompactReturn
open PainleveNearZeroReturn PainleveNativeActual PainleveNativeEnergy PainleveOriginalContour
open PainleveInitialMatching PainlevePositiveSuffix PainleveCriticalSegment
open scoped _root_.Topology

/-- The new inverse is the SAME previously constructed genuine slow solution. -/
theorem actual_slow_equals_inverse {ζ a B : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    (ha : 0 < a) {s z : ℂ} (hs : s ∈ fixedBulkCompact ζ) (hz : ‖z‖ = 1)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (flowRadius ζ) B (slowState s z) f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) a) :
    affineSchwarzClock s z t ∈ schwarzImage ∧
      inverseSlowState s z t = slowTrajectory a (slowState s z) f t := by
  have hu : t / a ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩
  have hd := unit_slow_actual_domain hζ hζsmall hs hz hf (t / a)
  have hbase := compactReturnDomain_subset
    (bulkOuter_domain hζ hζsmall (fixedBulk_mem_outer hζ.le hs))
  have hc : globalOriginalSchwarz (slowTrajectory a (slowState s z) f t 0) =
      affineSchwarzClock s z t := by
    simpa only [affineSchwarzClock, flowProduct, slowSchwarzFrequency] using
      physical_slow_schwarz_clock hζ hζsmall ha hs hz hf ht
  have hmem : affineSchwarzClock s z t ∈ schwarzImage := by
    rw [← hc]
    exact schwarz_mem_image hd.1.1
  have hS : inverseSlowS s z t = slowTrajectory a (slowState s z) f t 0 := by
    rw [inverseSlowS, ← hc]
    exact schwarzInverse_left hd.1.1
  have hcons := unit_slow_conserved hζ hζsmall hs hz hf (t / a) hu
  rw [← (globalOriginal_pair_eq_local hd.1).1,
    ← (globalOriginal_pair_eq_local hbase).1] at hcons
  have hZ : inverseSlowZ s z t = slowTrajectory a (slowState s z) f t 1 := by
    rw [inverseSlowZ, hS]
    apply (div_eq_iff (globalOriginalJ_ne_zero hd.1.1)).mpr
    exact hcons.symm
  refine ⟨hmem, ?_⟩
  ext i
  fin_cases i
  · exact hS
  · exact hZ

lemma actual_slow_clock_compact {ζ a B : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    (ha : 0 < a) {s z : ℂ} (hs : s ∈ fixedBulkCompact ζ) (hz : ‖z‖ = 1)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (flowRadius ζ) B (slowState s z) f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) a) :
    affineSchwarzClock s z t ∈ globalOriginalSchwarz '' bulkOuter ζ := by
  have hv : ‖f (prefixProjection (t / a))‖ ≤ flowRadius ζ := by
    simpa only [slowPath, add_sub_cancel_left] using unit_slow_tube hf (t / a)
  have he := (shifted_state_tube hζ hs hz hv).1
  have hi := actual_slow_equals_inverse hζ hζsmall ha hs hz hf ht
  refine ⟨slowTrajectory a (slowState s z) f t 0, he, ?_⟩
  rw [← hi.2]
  exact inverseSlowS_clock hi.1

lemma slow_frequency_norm_bound {s z : ℂ} (hs : s ∈ upperParameterDomain) (hz : ‖z‖ = 1) :
    ‖48 * (Real.pi : ℂ) * I / (5 * flowProduct s z)‖ ≤ 400 * Real.pi + 1 := by
  have hJ := globalOriginalJ_norm_lower hs
  have he : ‖48 * (Real.pi : ℂ) * I / (5 * flowProduct s z)‖ =
      48 * Real.pi / (5 * ‖globalOriginalJ s‖) := by
    simp only [flowProduct, norm_div, norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, norm_I, hz, one_mul, mul_one]
  rw [he]
  calc
    _ ≤ 48 * Real.pi / (5 * (1 / 32)) := by gcongr
    _ = (1536 / 5) * Real.pi := by ring
    _ ≤ 400 * Real.pi + 1 := by linarith [Real.pi_pos]

/-- The actual returns on the old block shadow the explicit inverse ODE, not an inverse grid. -/
theorem actual_block_inverse_shadow {ζ a C K B : ℝ} (hζ : 0 < ζ)
    (hζsmall : ζ ≤ 1 / 16) (ha : 0 < a) {next : ℂ → ℂ} {x : ℂ}
    (hx : 0 < ‖x‖) (hs : upperEnergy x ∈ fixedBulkCompact ζ)
    {f : PrefixSpace} (hb : IsActualAdiabaticBlock ζ a C K B next x f)
    {k : ℕ} (hk : k ≤ macroCount a ‖x‖) :
    ‖compactScaledState ‖x‖ (compactOrbit next x k) -
      inverseSlowState (upperEnergy x) (x / (‖x‖ : ℂ)) ((k : ℝ) / ‖x‖)‖ ≤ K / ‖x‖ := by
  have hz : ‖x / (‖x‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hx, div_self hx.ne']
  have ht : (k : ℝ) / ‖x‖ ∈ Icc (0 : ℝ) a := by
    refine ⟨div_nonneg (Nat.cast_nonneg k) hx.le, (div_le_iff₀ hx).mpr ?_⟩
    exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (mul_nonneg ha.le hx.le))
  rw [(actual_slow_equals_inverse hζ hζsmall ha hs hz hb.1 ht).2]
  exact hb.2.2.2.2.1 k hk

/-- No new clock membership is assumed: the same actual blocks provide a compact old image.
The constructed h>0 is uniform in n, but this theorem extends the slow model only. -/
theorem exists_actual_family_inverse_extension {ζ a C K B : ℝ} (hζ : 0 < ζ)
    (hζsmall : ζ ≤ 1 / 16) (ha : 0 < a) (next : ℂ → ℂ)
    (b : ℕ → ℂ) (f : ℕ → PrefixSpace)
    (hparent : ∀ᶠ n in atTop, 0 < ‖b n‖ ∧ upperEnergy (b n) ∈ fixedBulkCompact ζ ∧
      IsActualAdiabaticBlock ζ a C K B next (b n) (f n)) :
    ∃ h : ℝ, 0 < h ∧ ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧
      (∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) (a + h),
        affineSchwarzClock (upperEnergy (b n)) (b n / (‖b n‖ : ℂ)) t ∈ L ∧
        HasDerivAt (inverseSlowState (upperEnergy (b n)) (b n / (‖b n‖ : ℂ)))
          (globalSlowField (inverseSlowState (upperEnergy (b n))
            (b n / (‖b n‖ : ℂ)) t)) t) := by
  let Q := globalOriginalSchwarz '' bulkOuter ζ
  have hQD : Q ⊆ schwarzImage := by
    rintro _ ⟨s, hs, rfl⟩
    exact schwarz_mem_image (compactReturnDomain_subset (bulkOuter_domain hζ hζsmall hs)).1
  have hQc : IsCompact Q := (bulkOuter_compact ζ).image_of_continuousOn
    (globalOriginalSchwarz_analytic.continuousOn.mono (fun _ hs =>
      (compactReturnDomain_subset (bulkOuter_domain hζ hζsmall hs)).1))
  let P := fun n : ℕ => 0 < ‖b n‖ ∧ upperEnergy (b n) ∈ fixedBulkCompact ζ ∧
    IsActualAdiabaticBlock ζ a C K B next (b n) (f n)
  have hz (n : ℕ) (hn : P n) : ‖b n / (‖b n‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hn.1, div_self hn.1.ne']
  have hs (n : ℕ) (hn : P n) : upperEnergy (b n) ∈ upperParameterDomain :=
    (compactReturnDomain_subset (bulkOuter_domain hζ hζsmall
      (fixedBulk_mem_outer hζ.le hn.2.1))).1
  obtain ⟨h, hh, L, hLc, hLD, hpaths⟩ := exists_uniform_affine_extension ha.le
    (by positivity : 0 < 400 * Real.pi + 1) Q hQc hQD
    (fun n => upperEnergy (b n)) (fun n => b n / (‖b n‖ : ℂ)) P
    (fun n hn => slow_frequency_norm_bound (hs n hn) (hz n hn))
    (fun n hn t ht => actual_slow_clock_compact hζ hζsmall ha hn.2.1 (hz n hn) hn.2.2.1 ht)
  refine ⟨h, hh, L, hLc, hLD, ?_⟩
  filter_upwards [hparent] with n hn
  intro t ht
  have hpath := hpaths n hn t ht
  refine ⟨hpath, inverseSlowState_hasDerivAt (hs n hn) ?_ (hLD hpath)⟩
  exact norm_pos_iff.mp (by rw [hz n hn]; norm_num)


/-- A single original producer with a genuinely constructed longer inverse-flow clock.
The actual-return shadow range remains the original a-block, explicitly and separately. -/
theorem exists_original_inverse_flow_extension :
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
      (∀ᶠ n : ℕ in atTop, ∀ k ≤ macroCount a ‖originalBulkPoint ζ x p c q τ n‖,
        ‖compactScaledState ‖originalBulkPoint ζ x p c q τ n‖
            (compactOrbit next (originalBulkPoint ζ x p c q τ n) k) -
          inverseSlowState (upperEnergy (originalBulkPoint ζ x p c q τ n))
            (originalBulkPoint ζ x p c q τ n / (‖originalBulkPoint ζ x p c q τ n‖ : ℂ))
            ((k : ℝ) / ‖originalBulkPoint ζ x p c q τ n‖)‖ ≤
              K / ‖originalBulkPoint ζ x p c q τ n‖) ∧
      (∃ h : ℝ, 0 < h ∧ ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧
        ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) (a + h),
          affineSchwarzClock (upperEnergy (originalBulkPoint ζ x p c q τ n))
            (originalBulkPoint ζ x p c q τ n / (‖originalBulkPoint ζ x p c q τ n‖ : ℂ)) t ∈ L ∧
          HasDerivAt (inverseSlowState (upperEnergy (originalBulkPoint ζ x p c q τ n))
            (originalBulkPoint ζ x p c q τ n / (‖originalBulkPoint ζ x p c q τ n‖ : ℂ)))
            (globalSlowField
              (inverseSlowState (upperEnergy (originalBulkPoint ζ x p c q τ n))
              (originalBulkPoint ζ x p c q τ n / (‖originalBulkPoint ζ x p c q τ n‖ : ℂ)) t))
            t) := by
  obtain ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase⟩ :=
      exists_original_bulk_epsilon_phase_block
  let b := originalBulkPoint ζ x p c q τ
  have hb : ∀ᶠ n in atTop, 0 < ‖b n‖ ∧ upperEnergy (b n) ∈ fixedBulkCompact ζ ∧
      IsActualAdiabaticBlock ζ a C K B next (b n) (f n) := by
    filter_upwards [hparent, hNorm.eventually_gt_atTop 0] with n hn hp
    exact ⟨hp, (bulk_exit_ordinary_start hn.2.2.1).2.2.2, hn.2.2.2.2⟩
  have hshadow : ∀ᶠ n in atTop, ∀ k ≤ macroCount a ‖b n‖,
      ‖compactScaledState ‖b n‖ (compactOrbit next (b n) k) -
        inverseSlowState (upperEnergy (b n)) (b n / (‖b n‖ : ℂ)) ((k : ℝ) / ‖b n‖)‖ ≤
          K / ‖b n‖ := by
    filter_upwards [hb] with n hn
    intro k hk
    exact actual_block_inverse_shadow hζ hζsmall ha hn.1 hn.2.1 hn.2.2 hk
  have hExtension := exists_actual_family_inverse_extension hζ hζsmall ha next b f hb
  exact ⟨ζ, R, a, C, K, B, P, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hK, hB, hP, hcompact, hsub, hm, hback,
    hparent, hNorm, hIm, hdefect, hcount, hratio, hQ, hphase, hphaseUniform,
    hOriginalQ, hFrequency, hOriginalPhase, hshadow, hExtension⟩

end WP.Analysis.PainleveGlobalSlowFlow
