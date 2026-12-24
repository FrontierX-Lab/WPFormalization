import Papers.WP.Proof.Analysis.Painleve.CCH.CompactCorrectedQBudget

/-! One original matching tuple supplies a genuine macroscopic actual adiabatic block. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveBulkAdiabatic
open Complex Set Filter Metric MeasureTheory Finset
open PainleveFiniteBulk PainleveNearZeroReturn PainleveCompactReturn PainlevePositivePrefix
open PainlevePositiveSuffix PainleveCriticalSegment PainleveNativeElliptic
open PainleveNote9FullDomain PainleveNativeActual PainleveNativeEnergy PainleveOriginalContour
open PainleveBorel PainleveEntranceEnergy PainleveEntranceSequence PainleveLogEntrance
open PainleveInitialMatching
open scoped Topology NNReal

def macroCount (a ρ : ℝ) : ℕ := ⌊a * ρ⌋₊

/-- The Banach curve uses unit time; this is its physical slow-time parametrization. -/
def slowTrajectory (a : ℝ) (y : PrefixState) (f : PrefixSpace) (t : ℝ) : PrefixState :=
  slowPath y f (t / a)

lemma slowTrajectory_grid (a ρ : ℝ) (y : PrefixState) (f : PrefixSpace) (k : ℕ) :
    slowTrajectory a y f ((k : ℝ) / ρ) = slowPath y f (slowGrid a ρ k) := by
  unfold slowTrajectory slowGrid
  rw [div_div, mul_comm ρ a]

lemma slowTrajectory_hasDerivWithinAt {a r B : ℝ} (ha : 0 < a)
    {y : PrefixState} {f : PrefixSpace} (hf : IsUnitSlowFlow a r B y f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) a) :
    HasDerivWithinAt (slowTrajectory a y f) (slowField (slowTrajectory a y f t))
      (Icc (0 : ℝ) a) t := by
  have hmap : MapsTo (fun u : ℝ => u / a) (Icc (0 : ℝ) a) (Icc (0 : ℝ) 1) := by
    intro u hu
    exact ⟨div_nonneg hu.1 ha.le, (div_le_one ha).mpr hu.2⟩
  have hd := (hf.2.2.2 (t / a) (hmap ht)).scomp t
    ((hasDerivWithinAt_id t (Icc (0 : ℝ) a)).div_const a) hmap
  have hc : (1 / a : ℝ) * a = 1 := by field_simp
  convert hd using 1
  · rfl
  · simp only [smul_smul, hc, one_smul, slowTrajectory]

/-- All trajectory, regularity, guard and approximation clauses are proved outputs. -/
def IsActualAdiabaticBlock (ζ a C K B : ℝ) (next : ℂ → ℂ) (x : ℂ)
    (f : PrefixSpace) : Prop :=
  IsUnitSlowFlow a (flowRadius ζ) B (compactScaledState ‖x‖ x) f ∧
  (∀ t ∈ Icc (0 : ℝ) 1,
    slowPath (compactScaledState ‖x‖ x) f t 1 *
      positiveNote9Period (slowPath (compactScaledState ‖x‖ x) f t 0) =
        (x / (‖x‖ : ℂ)) * positiveNote9Period (upperEnergy x)) ∧
  (∀ k ≤ macroCount a ‖x‖, OrdinaryUpperEntrance (compactOrbit next x k) ∧
    upperEnergy (compactOrbit next x k) ∈ bulkOuter ζ ∧
    ‖x‖ / 2 ≤ ‖compactOrbit next x k‖ ∧ ‖compactOrbit next x k‖ ≤ 2 * ‖x‖ ∧
      (compactOrbit next x k).im ≤ -‖x‖ / 8) ∧
  (∀ k < macroCount a ‖x‖,
    ActualCompactStep C (compactOrbit next x k) (compactOrbit next x (k + 1))) ∧
  (∀ k ≤ macroCount a ‖x‖,
    ‖compactScaledState ‖x‖ (compactOrbit next x k) -
      slowTrajectory a (compactScaledState ‖x‖ x) f ((k : ℝ) / ‖x‖)‖ ≤ K / ‖x‖) ∧
  (∀ k ≤ macroCount a ‖x‖,
    ‖correctedCompactQ (compactOrbit next x) k - correctedCompactQ (compactOrbit next x) 0‖ ≤
      K / ‖x‖)

lemma exists_outer_static_bound {ζ : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ s ∈ bulkOuter ζ, ∀ i, ‖compactStaticData s i‖ ≤ H := by
  obtain ⟨H, hb⟩ := (bulkOuter_compact ζ).exists_bound_of_continuousOn
    (compactStaticData_continuous.mono
      ((bulkOuter_domain hζ hζsmall).trans compactReturnDomain_subset))
  refine ⟨max H 1, le_max_right _ _, ?_⟩
  intro s hs i
  exact (norm_le_pi_norm _ i).trans ((hb s hs).trans (le_max_left _ _))

lemma exists_macro_time {r V B D : ℝ} (hr : 0 < r) (hV : 0 < V)
    (hB : 0 < B) (hD : 0 < D) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      a * V ≤ r / 8 ∧ a * B ≤ r / 2 ∧ a * D ≤ 1 / 2 := by
  let a := min (r / (8 * V)) (min (r / (2 * B)) (min (1 / (2 * D)) 1))
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a, ha, (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)), ?_, ?_, ?_⟩
  · have hh : a ≤ r / (8 * V) := min_le_left _ _
    have hi := (le_div_iff₀ (show 0 < 8 * V by positivity)).mp hh
    nlinarith
  · have hh : a ≤ r / (2 * B) := (min_le_right _ _).trans (min_le_left _ _)
    have hi := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp hh
    nlinarith
  · have hh : a ≤ 1 / (2 * D) := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    have hi := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp hh
    nlinarith

theorem exists_actual_adiabatic_block_constants {ζ : ℝ} (hζ : 0 < ζ)
    (hζsmall : ζ ≤ 1 / 16) : ∃ (a C K B T : ℝ) (next : ℂ → ℂ),
    0 < a ∧ 0 < C ∧ 0 < K ∧ 0 < B ∧ 1 ≤ T ∧
      ∀ x : ℂ, T ≤ ‖x‖ → x.im ≤ -‖x‖ / 4 →
        upperEnergy x ∈ fixedBulkCompact ζ → OrdinaryUpperEntrance x →
          ∃ f : PrefixSpace, IsActualAdiabaticBlock ζ a C K B next x f := by
  obtain ⟨T₀, R, C, V, next, hT₀, hR, hC, hV, hnext, _hback⟩ :=
    exists_actual_compact_next hζ hζsmall
  obtain ⟨H, hH, _hb₀, hslow⟩ := exists_slow_bounds hζ hζsmall
  obtain ⟨H₂, hH₂, hstatic⟩ := exists_outer_static_bound hζ hζsmall
  let B := flowBound H
  let D := flowLip H
  let E := compactEulerBound H₂ C
  have hB : 0 < B := by dsimp [B, flowBound]; linarith
  have hD : 0 < D := by dsimp [D, flowLip]; positivity
  have hE : 0 < E := by dsimp [E, compactEulerBound]; positivity
  obtain ⟨a, ha, _ha₁, haV, haB, haD⟩ :=
    exists_macro_time (flowRadius_pos hζ) hV hB hD
  let K := 4 * a * C + (E + D * B) * a * Real.exp (D * a) + 1
  let T := 2 * T₀ + 16 * (R + 2) + 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hT : 1 ≤ T := by dsimp [T]; linarith
  refine ⟨a, C, K, B, T, next, ha, hC, hK, hB, hT, ?_⟩
  intro x hx hix hs hox
  let ρ := ‖x‖
  let y := compactScaledState ρ x
  let m := macroCount a ρ
  have hρ₁ : 1 ≤ ρ := hT.trans hx
  have hρ : 0 < ρ := by linarith
  have hTρ : 2 * T₀ ≤ ρ := by dsimp [T] at hx; linarith
  have hRρ : 16 * (R + 2) ≤ ρ := by dsimp [T] at hx; linarith
  have hm : (m : ℝ) ≤ a * ρ := Nat.floor_le (by positivity)
  have hzn : ‖x / (ρ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact div_self hρ.ne'
  obtain ⟨hb, hl⟩ := hslow (upperEnergy x) hs (x / (ρ : ℂ)) hzn
  obtain ⟨f, hf⟩ := exists_unit_slow_flow (flowRadius_pos hζ) hB.le ha
    (haB.trans (by linarith [flowRadius_pos hζ])) haD y hb hl
  obtain ⟨hpref, hguard, hsteps⟩ := actual_compact_prefix_bounds hζ hV hR hρ hTρ hRρ
    haV next hnext rfl hix hs hox m hm
  have htube : ∀ k ≤ m, ‖compactScaledState ρ (compactOrbit next x k) - y‖ ≤ flowRadius ζ := by
    intro k hk
    rw [compact_scaled_state_difference hρ]
    apply max_le
    · apply (hpref k hk).2.2.trans
      have hkR : (k : ℝ) ≤ a * ρ :=
        (show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hk).trans hm
      apply (div_le_iff₀ hρ).mpr
      have hprod := mul_le_mul_of_nonneg_right hkR hV.le
      have hsize := mul_le_mul_of_nonneg_right haV hρ.le
      nlinarith [flowRadius_pos hζ]
    · apply (div_le_div_of_nonneg_right (hpref k hk).2.1 hρ.le).trans
      have hkR : (k : ℝ) ≤ a * ρ :=
        (show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hk).trans hm
      apply (div_le_iff₀ hρ).mpr
      have hprod := mul_le_mul_of_nonneg_right hkR hV.le
      have hsize := mul_le_mul_of_nonneg_right haV hρ.le
      nlinarith [flowRadius_pos hζ]
  have hEuler : ∀ k < m,
      ‖compactScaledState ρ (compactOrbit next x (k + 1)) -
        compactScaledState ρ (compactOrbit next x k) -
          (1 / ρ : ℝ) • slowField (compactScaledState ρ (compactOrbit next x k))‖ ≤ E / ρ ^ 2 := by
    intro k hk
    have hg := hguard k (by omega)
    have hbstatic := hstatic _ hg.1.1
    exact (hsteps k hk).euler_defect hH₂ hC.le hρ₁ (hT₀.trans hg.1.2.1) hg.2.1
      (hbstatic 0) (hbstatic 1)
      (static_time_correction_bound hH₂ (bulkOuter_domain hζ hζsmall hg.1.1) hbstatic)
  have hshadow := finite_compact_euler_shadow ha hB.le hD.le hE.le hρ hf hb hl
    (fun k => compactScaledState ρ (compactOrbit next x k)) rfl m hm htube hEuler
  refine ⟨f, hf, unit_slow_conserved hζ hζsmall hs hzn hf, ?_, hsteps, ?_, ?_⟩
  · intro k hk
    have hg := hguard k hk
    exact ⟨(hpref k hk).1, hg.1.1, hg.2⟩
  · intro k hk
    rw [slowTrajectory_grid]
    apply (hshadow k hk).trans
    apply div_le_div_of_nonneg_right _ hρ.le
    dsimp [K]
    have hh : 0 ≤ 4 * a * C := by positivity
    linarith
  · intro k hk
    have hkR : (k : ℝ) ≤ a * ρ :=
      (show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hk).trans hm
    have hbQ := finite_correctedQ_scaled_budget hC.le hρ (compactOrbit next x) k hkR
      (fun j hj => hsteps j (lt_of_lt_of_le hj hk))
      (fun j hj => (hguard j (le_trans (Nat.le_of_lt hj) hk)).2.1)
    apply hbQ.trans
    apply div_le_div_of_nonneg_right _ hρ.le
    dsimp [K]
    have hh : 0 ≤ (E + D * B) * a * Real.exp (D * a) := by positivity
    linarith

def originalBulkPoint (ζ : ℝ) (x : ℕ → ℂ) (p : ℕ → Fin 3 → PrefixSpace)
    (c : ℕ → PrefixSpace) (q : ℕ → Fin 3 → PrefixSpace) (τ : ℕ → ℕ) (n : ℕ) : ℂ :=
  bulkOrbit ζ (firstReturnPoint x p c q n) (τ n)

lemma bulk_exit_parameter_small {ζ : ℝ} {x : ℂ} {τ : ℕ}
    (he : IsActualFiniteBulkExit ζ x τ) : ζ ≤ 1 / 16 := by
  obtain ⟨_hτ, _hτmax, _hpre, _hdis, ha, hK, _hlo, _hup, _hi⟩ := he
  have hh : ζ ≤ ‖upperEnergy (bulkOrbit ζ x τ)‖ :=
    hK.1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hn := ha.1.2.1
  have hR := bulk_constants_spec.2.1
  linarith [nearZeroRadius_small]

lemma bulk_exit_ordinary_start {ζ : ℝ} {x : ℂ} {τ : ℕ}
    (he : IsActualFiniteBulkExit ζ x τ) :
    OrdinaryUpperEntrance (bulkOrbit ζ x τ) ∧ 1 ≤ ‖bulkOrbit ζ x τ‖ ∧
      (bulkOrbit ζ x τ).im ≤ -‖bulkOrbit ζ x τ‖ / 4 ∧
        upperEnergy (bulkOrbit ζ x τ) ∈ fixedBulkCompact ζ := by
  obtain ⟨_hτ, _hτmax, _hpre, _hdis, ha, hK, _hlo, _hup, _hi⟩ := he
  obtain ⟨hi, _hT, hreg, hval, hjet⟩ := ha
  obtain ⟨_hspos, _hsnorm, _hscone, hnorm, him, hphase, _hprod⟩ := hi
  refine ⟨⟨hreg, hval, hjet⟩, hnorm, ?_, hK⟩
  have hn := Complex.norm_le_abs_re_add_abs_im (bulkOrbit ζ x τ)
  rw [abs_of_neg him] at hn
  linarith

lemma bulk_exit_normalized_im {ζ : ℝ} {x : ℂ} {τ : ℕ}
    (he : IsActualFiniteBulkExit ζ x τ) :
    (bulkOrbit ζ x τ / (‖bulkOrbit ζ x τ‖ : ℂ)).im ≤ -1 / 4 := by
  have hh := bulk_exit_ordinary_start he
  have hp : 0 < ‖bulkOrbit ζ x τ‖ := lt_of_lt_of_le (by norm_num) hh.2.1
  rw [Complex.div_ofReal_im]
  apply (div_le_iff₀ hp).mpr
  nlinarith [hh.2.2.1]

lemma macro_count_family_limits {a : ℝ} (ha : 0 < a) (b : ℕ → ℂ)
    (hb : Tendsto (fun n => ‖b n‖) atTop atTop) :
    Tendsto (fun n => macroCount a ‖b n‖) atTop atTop ∧
      Tendsto (fun n => (macroCount a ‖b n‖ : ℝ) / ‖b n‖) atTop (𝓝 a) := by
  constructor
  · exact tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop ha hb)
  · exact (tendsto_nat_floor_mul_div_atTop ha.le).comp hb

lemma actual_correctedQ_family_limit {ζ a C K B : ℝ} (next : ℂ → ℂ)
    (b : ℕ → ℂ) (f : ℕ → PrefixSpace)
    (hn : Tendsto (fun n => ‖b n‖) atTop atTop)
    (hf : ∀ᶠ n : ℕ in atTop, IsActualAdiabaticBlock ζ a C K B next (b n) (f n)) :
    Tendsto (fun n => correctedCompactQ (compactOrbit next (b n)) (macroCount a ‖b n‖) -
      correctedCompactQ (compactOrbit next (b n)) 0) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbudget : Tendsto (fun n => K / ‖b n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hn))
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hbudget
  filter_upwards [hf] with n hn
  exact hn.2.2.2.2.2 _ le_rfl

theorem exists_actual_bulk_adiabatic_block :
    ∃ (ζ R a C K B : ℝ) (w x : ℕ → ℂ) (N₀ : ℕ)
      (p : ℕ → Fin 3 → PrefixSpace) (c : ℕ → PrefixSpace)
      (q : ℕ → Fin 3 → PrefixSpace) (τ : ℕ → ℕ) (next : ℂ → ℂ) (f : ℕ → PrefixSpace),
      0 < ζ ∧ ζ ≤ 1 / 16 ∧ 0 < R ∧ 0 < a ∧ 0 < C ∧ 0 < K ∧ 0 < B ∧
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
        atTop (𝓝 0) := by
  classical
  obtain ⟨ζ, R, w, x, N₀, p, c, q, τ, hζ, hR, hK, hKsub, hm, hback,
    hparent, hNorm, hIm, hdefect⟩ := exists_actual_entrance_to_fixed_bulk
  obtain ⟨n₁, hn₁⟩ := hparent.exists
  have hζsmall : ζ ≤ 1 / 16 := bulk_exit_parameter_small hn₁.2.2.1
  obtain ⟨a, C, K, B, T, next, ha, hC, hKpos, hB, _hT, hblocks⟩ :=
    exists_actual_adiabatic_block_constants hζ hζsmall
  let b := originalBulkPoint ζ x p c q τ
  let valid := fun n : ℕ => T ≤ ‖b n‖ ∧ (b n).im ≤ -‖b n‖ / 4 ∧
    upperEnergy (b n) ∈ fixedBulkCompact ζ ∧ OrdinaryUpperEntrance (b n)
  let f := fun n : ℕ => if h : valid n then
    Classical.choose (hblocks (b n) h.1 h.2.1 h.2.2.1 h.2.2.2) else 0
  have hvalid : ∀ᶠ n : ℕ in atTop, valid n := by
    filter_upwards [hparent, hNorm.eventually_ge_atTop T] with n hn hTn
    have hh := bulk_exit_ordinary_start hn.2.2.1
    exact ⟨hTn, hh.2.2.1, hh.2.2.2, hh.1⟩
  have hblock : ∀ᶠ n : ℕ in atTop, IsActualAdiabaticBlock ζ a C K B next (b n) (f n) := by
    filter_upwards [hvalid] with n hn
    simpa only [f, dite_eq_left hn] using
      Classical.choose_spec (hblocks (b n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2)
  obtain ⟨hcount, hratio⟩ := macro_count_family_limits ha b hNorm
  have hQ := actual_correctedQ_family_limit next b f hNorm hblock
  refine ⟨ζ, R, a, C, K, B, w, x, N₀, p, c, q, τ, next, f,
    hζ, hζsmall, hR, ha, hC, hKpos, hB, hK, hKsub, hm, hback, ?_,
      hNorm, hIm, hdefect, hcount, hratio, hQ⟩
  filter_upwards [hparent, hblock] with n hn hb
  exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, hb⟩

end WP.Analysis.PainleveBulkAdiabatic

