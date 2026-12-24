import Papers.WP.Proof.Analysis.Painleve.CCH.ActualRestartCompactGuards

/-! A proved actual restart block, using the original fixed rho rather than a hidden rescaling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveLongerBlock
open Complex Set Filter Metric MeasureTheory Finset
open PainleveGlobalSlowFlow PainleveOriginalBulkQ PainleveBulkSchwarzPhase
open PainleveBulkAdiabatic PainleveGlobalPeriods PainleveFiniteBulk PainleveCompactReturn
open PainleveNearZeroReturn PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain PainleveNativeActual PainleveNativeEnergy
open PainleveOriginalContour PainleveInitialMatching
open scoped _root_.Topology NNReal

def IsActualRestartBlock (ζ d C K B : ℝ) (next : ℂ → ℂ) (ρ : ℝ) (y : ℂ)
    (f : PrefixSpace) : Prop :=
  IsUnitSlowFlow d (restartRadius ζ) B (compactScaledState ρ y) f ∧
  (∀ k ≤ macroCount d ρ, OrdinaryUpperEntrance (compactOrbit next y k) ∧
    upperEnergy (compactOrbit next y k) ∈ bulkOuter ζ ∧
    ρ / 2 ≤ ‖compactOrbit next y k‖ ∧ ‖compactOrbit next y k‖ ≤ 2 * ρ ∧
      (compactOrbit next y k).im ≤ -ρ / 32) ∧
  (∀ k < macroCount d ρ,
    ActualCompactStep C (compactOrbit next y k) (compactOrbit next y (k + 1))) ∧
  (∀ k ≤ macroCount d ρ,
    ‖compactScaledState ρ (compactOrbit next y k) -
      slowTrajectory d (compactScaledState ρ y) f ((k : ℝ) / ρ)‖ ≤ K / ρ) ∧
  (∀ k ≤ macroCount d ρ,
    ‖correctedCompactQ (compactOrbit next y) k - correctedCompactQ (compactOrbit next y) 0‖ ≤ K / ρ)

lemma exists_restart_slow_bounds {ζ : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ s ∈ restartInner ζ, ∀ z : ℂ,
      3 / 4 ≤ ‖z‖ → ‖z‖ ≤ 5 / 4 →
      (∀ v : PrefixState, ‖v‖ ≤ restartRadius ζ →
        ‖slowField (slowState s z + v)‖ ≤ flowBound H) ∧
      (∀ v w : PrefixState, ‖v‖ ≤ restartRadius ζ → ‖w‖ ≤ restartRadius ζ →
        ‖slowField (slowState s z + v) - slowField (slowState s z + w)‖ ≤
          flowLip H * ‖v - w‖) := by
  obtain ⟨H, hH, hb, hl⟩ := slowField_period_bounds (bulkOuter_compact ζ)
    (bulkOuter_domain hζ hζsmall) (bulkOuter_convex ζ)
  refine ⟨H, hH, ?_⟩
  intro s hs z hlo hhi
  constructor
  · intro v hv
    have ht := restart_state_tube hs hlo hhi hv
    exact slowField_norm (by linarith) (hb _ ht.1).1 (hb _ ht.1).2 ht.2.1
  · intro v w hv hw
    have ht := restart_state_tube hs hlo hhi hv
    have hu := restart_state_tube hs hlo hhi hw
    have hd := slowField_lip hH (hb _ hu.1).1
      (hl _ hu.1 _ ht.1).1 (hl _ hu.1 _ ht.1).2 ht.2.1 hu.2.1
    simpa only [add_sub_add_left_eq_sub, flowLip] using hd

/-- Geometry and actual supplier yield all guards and shadow estimates for the restart. -/
theorem exists_actual_restart_block_constants {ζ : ℝ} (hζ : 0 < ζ)
    (hζsmall : ζ ≤ 1 / 16) : ∃ (d C K B T : ℝ) (next : ℂ → ℂ),
    0 < d ∧ 0 < C ∧ 0 < K ∧ 0 < B ∧ 2 ≤ T ∧
      ∀ (ρ : ℝ) (y : ℂ), T ≤ ρ →
        3 * ρ / 4 ≤ ‖y‖ → ‖y‖ ≤ 5 * ρ / 4 → y.im ≤ -ρ / 16 →
        upperEnergy y ∈ restartInner ζ → OrdinaryUpperEntrance y →
          ∃ f : PrefixSpace, IsActualRestartBlock ζ d C K B next ρ y f := by
  obtain ⟨T₀, R, C, V, next, hT₀, hR, hC, hV, hnext, _hback⟩ :=
    exists_actual_compact_next hζ hζsmall
  obtain ⟨H, hH, hslow⟩ := exists_restart_slow_bounds hζ hζsmall
  obtain ⟨H₂, hH₂, hstatic⟩ := exists_outer_static_bound hζ hζsmall
  let B := flowBound H
  let D := flowLip H
  let E := compactEulerBound H₂ C
  have hB : 0 < B := by dsimp [B, flowBound]; linarith
  have hD : 0 < D := by dsimp [D, flowLip]; positivity
  have hE : 0 < E := by dsimp [E, compactEulerBound]; positivity
  obtain ⟨d, hd, _hd₁, hdV, hdB, hdD⟩ :=
    exists_macro_time (restartRadius_pos hζ) hV hB hD
  let K := 4 * d * C + (E + D * B) * d * Real.exp (D * d) + 1
  let T := 2 * T₀ + 32 * (R + 2) + 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hT : 2 ≤ T := by dsimp [T]; linarith
  refine ⟨d, C, K, B, T, next, hd, hC, hK, hB, hT, ?_⟩
  intro ρ y hTρ hylo hyhi hiy hs hoy
  have hρ₁ : 1 ≤ ρ := by linarith
  have hρ : 0 < ρ := by linarith
  have hTρ₀ : 2 * T₀ ≤ ρ := by dsimp [T] at hTρ; linarith
  have hRρ : 32 * (R + 2) ≤ ρ := by dsimp [T] at hTρ; linarith
  let u := compactScaledState ρ y
  let m := macroCount d ρ
  have hm : (m : ℝ) ≤ d * ρ := Nat.floor_le (by positivity)
  have hzlo : 3 / 4 ≤ ‖y / (ρ : ℂ)‖ := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    apply (le_div_iff₀ hρ).mpr
    linarith
  have hzhi : ‖y / (ρ : ℂ)‖ ≤ 5 / 4 := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    apply (div_le_iff₀ hρ).mpr
    linarith
  obtain ⟨hb, hl⟩ := hslow (upperEnergy y) hs (y / (ρ : ℂ)) hzlo hzhi
  obtain ⟨f, hf⟩ := exists_unit_slow_flow (restartRadius_pos hζ) hB.le hd
    (hdB.trans (by linarith [restartRadius_pos hζ])) hdD u hb hl
  obtain ⟨hpref, hguard, hsteps⟩ := actual_restart_prefix_bounds hζ hV hR hρ hTρ₀ hRρ
    hdV next hnext hylo hyhi hiy hs hoy m hm
  have htube : ∀ k ≤ m, ‖compactScaledState ρ (compactOrbit next y k) - u‖ ≤ restartRadius ζ := by
    intro k hk
    rw [compact_scaled_state_difference hρ]
    apply max_le
    · apply (hpref k hk).2.2.trans
      have hkR : (k : ℝ) ≤ d * ρ := (Nat.cast_le.mpr hk).trans hm
      apply (div_le_iff₀ hρ).mpr
      have hprod := mul_le_mul_of_nonneg_right hkR hV.le
      have hsize := mul_le_mul_of_nonneg_right hdV hρ.le
      nlinarith [restartRadius_pos hζ]
    · apply (div_le_div_of_nonneg_right (hpref k hk).2.1 hρ.le).trans
      have hkR : (k : ℝ) ≤ d * ρ := (Nat.cast_le.mpr hk).trans hm
      apply (div_le_iff₀ hρ).mpr
      have hprod := mul_le_mul_of_nonneg_right hkR hV.le
      have hsize := mul_le_mul_of_nonneg_right hdV hρ.le
      nlinarith [restartRadius_pos hζ]
  have hEuler : ∀ k < m,
      ‖compactScaledState ρ (compactOrbit next y (k + 1)) -
        compactScaledState ρ (compactOrbit next y k) -
          (1 / ρ : ℝ) • slowField (compactScaledState ρ (compactOrbit next y k))‖ ≤ E / ρ ^ 2 := by
    intro k hk
    have hg := hguard k hk.le
    have hbstatic := hstatic _ hg.1.1
    exact (hsteps k hk).euler_defect hH₂ hC.le hρ₁ (hT₀.trans hg.1.2.1) hg.2.1
      (hbstatic 0) (hbstatic 1)
      (static_time_correction_bound hH₂ (bulkOuter_domain hζ hζsmall hg.1.1) hbstatic)
  have hshadow := finite_compact_euler_shadow hd hB.le hD.le hE.le hρ hf hb hl
    (fun k => compactScaledState ρ (compactOrbit next y k)) rfl m hm htube hEuler
  refine ⟨f, hf, ?_, hsteps, ?_, ?_⟩
  · intro k hk
    have hg := hguard k hk
    exact ⟨(hpref k hk).1, hg.1.1, hg.2⟩
  · intro k hk
    rw [slowTrajectory_grid]
    apply (hshadow k hk).trans
    apply div_le_div_of_nonneg_right _ hρ.le
    dsimp [K]
    have hh : 0 ≤ 4 * d * C := by positivity
    linarith
  · intro k hk
    have hkR : (k : ℝ) ≤ d * ρ := (Nat.cast_le.mpr hk).trans hm
    have hbQ := finite_correctedQ_scaled_budget hC.le hρ (compactOrbit next y) k hkR
      (fun j hj => hsteps j (lt_of_lt_of_le hj hk))
      (fun j hj => (hguard j (le_trans hj.le hk)).2.1)
    apply hbQ.trans
    apply div_le_div_of_nonneg_right _ hρ.le
    dsimp [K]
    have hh : 0 ≤ (E + D * B) * d * Real.exp (D * d) := by positivity
    linarith


lemma restart_unit_actual_domain {ζ d B : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    {s z : ℂ} (hs : s ∈ restartInner ζ) (hzlo : 3 / 4 ≤ ‖z‖) (hzhi : ‖z‖ ≤ 5 / 4)
    {f : PrefixSpace} (hf : IsUnitSlowFlow d (restartRadius ζ) B (slowState s z) f)
    (t : ℝ) : slowPath (slowState s z) f t 0 ∈ note9FullDomain ∧
      1 / 2 ≤ ‖slowPath (slowState s z) f t 1‖ := by
  have hu : ‖f (prefixProjection t)‖ ≤ restartRadius ζ := by
    simpa only [slowPath, add_sub_cancel_left] using unit_slow_tube hf t
  have ht := restart_state_tube hs hzlo hzhi hu
  exact ⟨compactReturnDomain_subset (bulkOuter_domain hζ hζsmall ht.1), ht.2.1⟩

lemma restart_unit_conserved {ζ a B : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    {s z : ℂ} (hs : s ∈ restartInner ζ) (hzlo : 3 / 4 ≤ ‖z‖) (hzhi : ‖z‖ ≤ 5 / 4)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (restartRadius ζ) B (slowState s z) f) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      slowPath (slowState s z) f t 1 * positiveNote9Period (slowPath (slowState s z) f t 0) =
        z * positiveNote9Period s := by
  let u := slowPath (slowState s z) f
  have htube (t : ℝ) : u t 0 ∈ bulkOuter ζ ∧ 1 / 2 ≤ ‖u t 1‖ := by
    have hu : ‖f (prefixProjection t)‖ ≤ restartRadius ζ := by
      simpa only [slowPath, add_sub_cancel_left] using unit_slow_tube hf t
    exact (restart_state_tube hs hzlo hzhi hu).imp_right (fun h => h.1)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => u t 1 * positiveNote9Period (u t 0)) 0
        (Icc (0 : ℝ) 1) t := by
    have hdu := hf.2.2.2 t ht
    have hd₀ := hasDerivWithinAt_pi.mp hdu 0
    have hd₁ := hasDerivWithinAt_pi.mp hdu 1
    have hJP := positivePeriod_hasDerivAt
      (compactReturnDomain_subset (bulkOuter_domain hζ hζsmall (htube t).1))
    have hJ := hJP.scomp_hasDerivWithinAt t hd₀
    have hh := hd₁.mul hJ
    convert hh using 1
    · rfl
    change (0 : ℂ) = (a : ℂ) * positiveNote9ReciprocalPeriod (u t 0) *
      positiveNote9Period (u t 0) + u t 1 *
      ((a : ℂ) * (-2 * positiveNote9Period (u t 0) / u t 1) *
        (positiveNote9ReciprocalPeriod (u t 0) / 2))
    have hn : u t 1 ≠ 0 := norm_pos_iff.mp (by linarith [(htube t).2])
    field_simp
    ring
  intro t ht
  have hn := norm_image_sub_le_of_norm_deriv_le_segment' (C := (0 : ℝ)) hd
    (fun _ _ => by simp) t ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hn
  have hzero : u 0 = slowState s z := unit_slow_initial hf
  rw [hzero] at hn
  exact hn

lemma restart_unit_schwarz_hasDerivWithinAt {ζ a B : ℝ} (hζ : 0 < ζ)
    (hζsmall : ζ ≤ 1 / 16) {s z : ℂ} (hs : s ∈ restartInner ζ) (hzlo : 3 / 4 ≤ ‖z‖) (hzhi : ‖z‖ ≤ 5
      / 4)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (restartRadius ζ) B (slowState s z) f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun u : ℝ => globalOriginalSchwarz (slowPath (slowState s z) f u 0))
      ((a : ℂ) * slowSchwarzFrequency s z) (Icc (0 : ℝ) 1) t := by
  let u := slowPath (slowState s z) f
  have hdom := restart_unit_actual_domain hζ hζsmall hs hzlo hzhi hf t
  have hbase := compactReturnDomain_subset (bulkOuter_domain hζ hζsmall
    (restart_energy_guard (t := s) (by linarith : (0 : ℝ) ≤ ζ / 8) hs (by simp)))
  have hJt := (globalOriginal_pair_eq_local hdom.1).1
  have hJ0 := (globalOriginal_pair_eq_local hbase).1
  have hcons := restart_unit_conserved hζ hζsmall hs hzlo hzhi hf t ht
  rw [← hJt, ← hJ0] at hcons
  have hJs := globalOriginalJ_ne_zero hbase.1
  have hJu := globalOriginalJ_ne_zero hdom.1.1
  have hzu : u t 1 ≠ 0 := norm_pos_iff.mp (by linarith [hdom.2])
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd := (globalOriginalSchwarz_hasDerivAt hdom.1.1).scomp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mp (hf.2.2.2 t ht) 0)
  convert hd using 1
  · rfl
  · change (a : ℂ) * slowSchwarzFrequency s z =
      ((a : ℂ) * (-2 * positiveNote9Period (u t 0) / u t 1)) *
        (-24 * (Real.pi : ℂ) * I / (5 * globalOriginalJ (u t 0) ^ 2))
    rw [← hJt]
    have he : ((a : ℂ) * (-2 * globalOriginalJ (u t 0) / u t 1)) *
        (-24 * (Real.pi : ℂ) * I / (5 * globalOriginalJ (u t 0) ^ 2)) =
      (a : ℂ) * (48 * (Real.pi : ℂ) * I /
        (5 * (u t 1 * globalOriginalJ (u t 0)))) := by
      field_simp [hzu, hJu]
      ring
    rw [he]
    change (a : ℂ) * slowSchwarzFrequency s z =
      (a : ℂ) * (48 * (Real.pi : ℂ) * I /
        (5 * (slowPath (slowState s z) f t 1 *
          globalOriginalJ (slowPath (slowState s z) f t 0))))
    rw [hcons]
    rfl

/-- Genuine FTC makes the actual slow Schwarz coordinate affine in unit time. -/
theorem restart_unit_schwarz_clock {ζ a B : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    {s z : ℂ} (hs : s ∈ restartInner ζ) (hzlo : 3 / 4 ≤ ‖z‖) (hzhi : ‖z‖ ≤ 5 / 4)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (restartRadius ζ) B (slowState s z) f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    globalOriginalSchwarz (slowPath (slowState s z) f t 0) =
      globalOriginalSchwarz s + (a : ℂ) * slowSchwarzFrequency s z * (t : ℂ) := by
  let g : ℝ → ℂ := fun u => globalOriginalSchwarz (slowPath (slowState s z) f u 0) -
    (a : ℂ) * slowSchwarzFrequency s z * (u : ℂ)
  have hd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g 0 (Icc (0 : ℝ) 1) u := by
    have hk := restart_unit_schwarz_hasDerivWithinAt hζ hζsmall hs hzlo hzhi hf hu
    have hl := ((hasDerivWithinAt_id u (Icc (0 : ℝ) 1)).ofReal_comp).const_mul
      ((a : ℂ) * slowSchwarzFrequency s z)
    convert hk.sub hl using 1
    · funext v
      rfl
    · simp only [ofReal_one, mul_one, sub_self]
  have hn := norm_image_sub_le_of_norm_deriv_le_segment' (C := (0 : ℝ)) hd
    (fun _ _ => by simp) t ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hn
  have hu0 := unit_slow_initial hf
  change g t = g 0 at hn
  dsimp [g] at hn
  rw [hu0] at hn
  simp only [slowState, Matrix.cons_val_zero, mul_zero, sub_zero] at hn
  exact sub_eq_iff_eq_add.mp hn

/-- Reparametrization retains the true physical slow time and its frequency. -/
theorem restart_physical_schwarz_clock {ζ a B : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    (ha : 0 < a) {s z : ℂ} (hs : s ∈ restartInner ζ) (hzlo : 3 / 4 ≤ ‖z‖) (hzhi : ‖z‖ ≤ 5 / 4)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (restartRadius ζ) B (slowState s z) f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) a) :
    globalOriginalSchwarz (slowTrajectory a (slowState s z) f t 0) =
      globalOriginalSchwarz s + slowSchwarzFrequency s z * (t : ℂ) := by
  have hu : t / a ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩
  rw [slowTrajectory, restart_unit_schwarz_clock hζ hζsmall hs hzlo hzhi hf hu]
  push_cast
  field_simp [(show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne')]

theorem restart_slow_equals_inverse {ζ a B : ℝ} (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 16)
    (ha : 0 < a) {s z : ℂ} (hs : s ∈ restartInner ζ) (hzlo : 3 / 4 ≤ ‖z‖) (hzhi : ‖z‖ ≤ 5 / 4)
    {f : PrefixSpace} (hf : IsUnitSlowFlow a (restartRadius ζ) B (slowState s z) f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) a) :
    affineSchwarzClock s z t ∈ schwarzImage ∧
      inverseSlowState s z t = slowTrajectory a (slowState s z) f t := by
  have hu : t / a ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩
  have hd := restart_unit_actual_domain hζ hζsmall hs hzlo hzhi hf (t / a)
  have hbase := compactReturnDomain_subset
    (bulkOuter_domain hζ hζsmall (restart_energy_guard (t := s) (by linarith : (0 : ℝ) ≤ ζ / 8) hs
      (by simp)))
  have hc : globalOriginalSchwarz (slowTrajectory a (slowState s z) f t 0) =
      affineSchwarzClock s z t := by
    simpa only [affineSchwarzClock, flowProduct, slowSchwarzFrequency] using
      restart_physical_schwarz_clock hζ hζsmall ha hs hzlo hzhi hf ht
  have hmem : affineSchwarzClock s z t ∈ schwarzImage := by
    rw [← hc]
    exact schwarz_mem_image hd.1.1
  have hS : inverseSlowS s z t = slowTrajectory a (slowState s z) f t 0 := by
    rw [inverseSlowS, ← hc]
    exact schwarzInverse_left hd.1.1
  have hcons := restart_unit_conserved hζ hζsmall hs hzlo hzhi hf (t / a) hu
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

end WP.Analysis.PainleveLongerBlock
