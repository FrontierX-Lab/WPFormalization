import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCompactClockEstimates

/-! A genuine compact slow-model neighborhood supplies a finite actual ordinary-return bootstrap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveClockBootstrap
open Complex Set Filter Metric MeasureTheory
open PainleveAngularReturn PainleveMiddleClockPhase PainleveRealClockPhase PainleveGlobalSlowFlow
open PainleveClockDomain PainleveGlobalPeriods PainleveBulkAdiabatic PainleveCompactReturn
open PainlevePositivePrefix PainleveNativeElliptic PainleveNativeActual
open PainleveNote9FullDomain PainleveOriginalSchwarz PainleveCardano
open scoped _root_.Topology

def modelReferenceAngle (β M : ℝ) : ℝ := min (β / (2 * (M + 1))) (1 / 2)

lemma modelReferenceAngle_bounds {β M : ℝ} (hβ : 0 < β) (hM : 1 ≤ M) :
    0 < modelReferenceAngle β M ∧ modelReferenceAngle β M < 1 ∧
      modelReferenceAngle β M * (M + 1) ≤ β / 2 := by
  have hDen : 0 < 2 * (M + 1) := by linarith
  have hp : 0 < modelReferenceAngle β M := lt_min (div_pos hβ hDen) (by norm_num)
  have hu : modelReferenceAngle β M ≤ 1 / 2 := min_le_right _ _
  have hB := (le_div_iff₀ hDen).mp
    (show modelReferenceAngle β M ≤ β / (2 * (M + 1)) from min_le_left _ _)
  exact ⟨hp, by linarith, by nlinarith⟩

/-- Finite model geometry gives actual iterates, actual steps and their tube as outputs. -/
theorem exists_actual_model_bootstrap_constants (K : Set ℂ) (hK : IsCompact K)
    (hKD : K ⊆ compactReturnDomain) (hConv : Convex ℝ K)
    {T β M r : ℝ} (hT : 0 < T) (hβ : 0 < β) (hM : 1 ≤ M) (hr : 0 < r)
    (hr1 : r ≤ 1 / 2) (hrβ : r ≤ β / 2) :
    ∃ (N C A : ℝ) (next : ℂ → ℂ), 2 ≤ N ∧ 0 < C ∧ 0 < A ∧
      ∀ ρ : ℝ, N ≤ ρ → ∀ W : ℝ → PrefixState,
        (∀ t ∈ Icc (0 : ℝ) T,
          HasDerivWithinAt W (slowField (W t)) (Icc (0 : ℝ) T) t) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ s : ℂ, ‖s - W t 0‖ ≤ r → s ∈ K) →
        (∀ t ∈ Icc (0 : ℝ) T, 1 ≤ ‖W t 1‖ ∧ ‖W t 1‖ ≤ M ∧ (W t 1).im ≤ -β) →
        ∀ x : ℂ, OrdinaryUpperEntrance x → compactScaledState ρ x = W 0 →
          (∀ k ≤ macroCount T ρ, OrdinaryUpperEntrance (compactOrbit next x k) ∧
            ‖compactScaledState ρ (compactOrbit next x k) - W ((k : ℝ) / ρ)‖ ≤ A / ρ) ∧
          (∀ k < macroCount T ρ,
            ActualCompactStep C (compactOrbit next x k) (compactOrbit next x (k + 1))) := by
  obtain ⟨a, Mp, R, Tp, C, V, next, _ha, hMp, hR, hTp, hC, _hV, hNext, _hBack⟩ :=
    exists_actual_angular_compact_next K hK hKD
  obtain ⟨H, hH, hPeriods, hPeriodLip⟩ := slowField_period_bounds hK hKD hConv
  obtain ⟨H₀, hStatic₀⟩ := hK.exists_bound_of_continuousOn
    (compactStaticData_continuous.mono (hKD.trans compactReturnDomain_subset))
  let Hs := max H₀ 1
  have hHs : 1 ≤ Hs := le_max_right _ _
  have hStatic (s : ℂ) (hs : s ∈ K) (i : Fin 4) : ‖compactStaticData s i‖ ≤ Hs :=
    (norm_le_pi_norm _ i).trans ((hStatic₀ s hs).trans (le_max_left _ _))
  let D := flowLip H
  let B := flowBound H
  let E := compactEulerBound Hs C
  let A := (E + D * B) * T * Real.exp (D * T) + 1
  let θ := modelReferenceAngle β M
  have hθ := modelReferenceAngle_bounds hβ hM
  have hD : 0 ≤ D := by dsimp [D, flowLip]; positivity
  have hB : 0 ≤ B := by dsimp [B, flowBound]; positivity
  have hE : 0 ≤ E := by dsimp [E, compactEulerBound]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  let N := max 2 (max (2 * angularThreshold Tp R θ) (A / r))
  refine ⟨N, C, A, next, le_max_left _ _, hC, hA, ?_⟩
  intro ρ hN W hd hEnergy hState x hOrd hInitial
  have hρ1 : 1 ≤ ρ := by have hh := (le_max_left 2 _).trans hN; linarith
  have hρ : 0 < ρ := by linarith
  have hρp : 2 * angularThreshold Tp R θ ≤ ρ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hρA : A / r ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hAr : A / ρ ≤ r := (div_le_iff₀ hρ).mpr (by
    have hh := (div_le_iff₀ hr).mp hρA
    nlinarith)
  let m := macroCount T ρ
  have hm : (m : ℝ) ≤ T * ρ := Nat.floor_le (by positivity)
  have hGrid (k : ℕ) (hk : k ≤ m) : (k : ℝ) / ρ ∈ Icc (0 : ℝ) T :=
    ⟨by positivity, (div_le_iff₀ hρ).mpr ((Nat.cast_le.mpr hk).trans hm)⟩
  have hW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : W t 0 ∈ K :=
    hEnergy t ht _ (by simpa using hr.le)
  have hGeo (k : ℕ) (hk : k ≤ m) (u : ℂ)
      (hu : ‖compactScaledState ρ u - W ((k : ℝ) / ρ)‖ ≤ r) :
      upperEnergy u ∈ K ∧ angularThreshold Tp R θ ≤ ‖u‖ ∧
        u.im ≤ -θ * ‖u‖ ∧ ρ / 2 ≤ ‖u‖ := by
    have hs := hState _ (hGrid k hk)
    have hg := state_neighborhood_geometry hρ hr1 hrβ hs.1 hs.2.1 hs.2.2 hu
    have hS := (norm_le_pi_norm (compactScaledState ρ u - W ((k : ℝ) / ρ)) 0).trans hu
    change ‖upperEnergy u - W ((k : ℝ) / ρ) 0‖ ≤ r at hS
    have hAng : u.im ≤ -θ * ‖u‖ := by
      have hProd := mul_le_mul_of_nonneg_left hg.2.1 hθ.1.le
      have hh : u.im / ρ ≤ -θ * (‖u‖ / ρ) := by
        dsimp only [θ] at hProd ⊢
        nlinarith [hθ.2.2, hg.2.2]
      have hh' := mul_le_mul_of_nonneg_right hh hρ.le
      field_simp [hρ.ne'] at hh'
      nlinarith
    exact ⟨hEnergy _ (hGrid k hk) _ hS, by linarith [hg.1], hAng, hg.1⟩
  have hLip : ∀ k < m, ∀ u : ℂ,
      ‖compactScaledState ρ u - W ((k : ℝ) / ρ)‖ ≤ r →
      ‖slowField (compactScaledState ρ u) - slowField (W ((k : ℝ) / ρ))‖ ≤
        D * ‖compactScaledState ρ u - W ((k : ℝ) / ρ)‖ := by
    intro k hk u hu
    have hg := hGeo k hk.le u hu
    have hz := hState _ (hGrid k hk.le)
    have hzu : 1 / 2 ≤ ‖u / (ρ : ℂ)‖ := by
      rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
      exact (le_div_iff₀ hρ).mpr (by linarith [hg.2.2.2])
    exact slowField_lip hH (hPeriods _ (hW _ (hGrid k hk.le))).1
      (hPeriodLip _ (hW _ (hGrid k hk.le)) _ hg.1).1
      (hPeriodLip _ (hW _ (hGrid k hk.le)) _ hg.1).2 hzu (by linarith [hz.1])
  have hModelB : ∀ t ∈ Icc (0 : ℝ) T, ‖slowField (W t)‖ ≤ B := by
    intro t ht
    exact slowField_norm (by linarith) (hPeriods _ (hW t ht)).1
      (hPeriods _ (hW t ht)).2 (by linarith [(hState t ht).1])
  have hModelL : ∀ t ∈ Icc (0 : ℝ) T, ∀ u ∈ Icc (0 : ℝ) T,
      ‖slowField (W u) - slowField (W t)‖ ≤ D * ‖W u - W t‖ := by
    intro t ht u hu
    exact slowField_lip hH (hPeriods _ (hW t ht)).1
      (hPeriodLip _ (hW t ht) _ (hW u hu)).1
      (hPeriodLip _ (hW t ht) _ (hW u hu)).2
      (by linarith [(hState u hu).1]) (by linarith [(hState t ht).1])
  have hReady : ∀ k < m, ∀ u : ℂ, OrdinaryUpperEntrance u →
      ‖compactScaledState ρ u - W ((k : ℝ) / ρ)‖ ≤ r → ActualCompactStep C u (next u) := by
    intro k hk u ho hu
    have hg := hGeo k hk.le u hu
    obtain ⟨f, _hf, _he, hStep, _hHit, _hPath, _hX, _hS⟩ :=
      hNext θ hθ.1 hθ.2.1 u hg.1 hg.2.1 hg.2.2.1 ho
    exact hStep
  have hEuler : ∀ k < m, ∀ u : ℂ, OrdinaryUpperEntrance u →
      ‖compactScaledState ρ u - W ((k : ℝ) / ρ)‖ ≤ r → ActualCompactStep C u (next u) →
      ‖compactScaledState ρ (next u) - compactScaledState ρ u -
        (1 / ρ : ℝ) • slowField (compactScaledState ρ u)‖ ≤ E / ρ ^ 2 := by
    intro k hk u _ho hu hStep
    have hg := hGeo k hk.le u hu
    have hNorm : 1 ≤ ‖u‖ := by
      have hh := (le_max_left 2 _).trans hN
      linarith [hg.2.2.2]
    exact hStep.euler_defect hHs hC.le hρ1 hNorm hg.2.2.2
      (hStatic _ hg.1 0) (hStatic _ hg.1 1)
      (static_time_correction_bound hHs (hKD hg.1) (hStatic _ hg.1))
  have hBoot := finite_actual_clock_bootstrap hT.le hρ hr hD hE (mul_nonneg hD hB)
    next x (fun k => W ((k : ℝ) / ρ)) hOrd (by simpa using hInitial) m hm
    (hSmall := ?_) hReady hEuler
    (fun k hk => slow_model_grid_defect hB hD hρ W hd hModelB hModelL hm hk) hLip
  · refine ⟨?_, hBoot.2⟩
    intro k hk
    refine ⟨(hBoot.1 k hk).1, ((hBoot.1 k hk).2).trans ?_⟩
    apply div_le_div_of_nonneg_right _ hρ.le
    dsimp [A]
    linarith
  · apply le_trans ?_ hAr
    apply div_le_div_of_nonneg_right _ hρ.le
    dsimp [A]
    linarith

/-- Every compact energy image inside H and radius five has a convex compact neighborhood. -/
lemma exists_convex_energy_tube (K₀ : Set ℂ) (hK₀ : IsCompact K₀)
    (hD : K₀ ⊆ compactReturnDomain) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : Set ℂ, IsCompact K ∧ Convex ℝ K ∧ K ⊆ compactReturnDomain ∧
      ∀ s ∈ K₀, ∀ u : ℂ, ‖u - s‖ ≤ r → u ∈ K := by
  obtain ⟨d, hd, hIm⟩ := hK₀.exists_forall_le' Complex.continuous_im.continuousOn
    (fun s hs => (hD hs).1)
  obtain ⟨e, he, hNorm⟩ := hK₀.exists_forall_le'
    (continuous_const.sub continuous_norm).continuousOn (fun s hs => sub_pos.mpr (hD hs).2)
  let r := min d e / 2
  let K := closedBall (0 : ℂ) (5 - e / 2) ∩ {s : ℂ | d / 2 ≤ s.im}
  have hr : 0 < r := half_pos (lt_min hd he)
  have hrd : r ≤ d / 2 := by dsimp [r]; gcongr; exact min_le_left _ _
  have hre : r ≤ e / 2 := by dsimp [r]; gcongr; exact min_le_right _ _
  refine ⟨r, hr, K, (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im), ?_, ?_, ?_⟩
  · exact (convex_closedBall _ _).inter ((convex_Ici _).linear_preimage Complex.imLm)
  · intro s hs
    have hn : ‖s‖ ≤ 5 - e / 2 := by simpa only [mem_closedBall, dist_zero_right] using hs.1
    have hi : d / 2 ≤ s.im := hs.2
    exact ⟨by linarith, by linarith⟩
  · intro s hs u hu
    have hn := norm_le_norm_add_norm_sub s u
    rw [norm_sub_rev] at hn
    have hi := (abs_le.mp ((abs_im_le_norm (u - s)).trans hu)).1
    rw [sub_im] at hi
    have hnS : e ≤ 5 - ‖s‖ := hNorm s hs
    refine ⟨mem_closedBall.mpr (by simpa only [dist_zero_right] using
      (show ‖u‖ ≤ 5 - e / 2 by linarith)), ?_⟩
    change d / 2 ≤ u.im
    linarith [hIm s hs]

/-- A genuine clock path supplies actual ordinary iteration from its true initial zero. -/
theorem exists_actual_inverse_clock_constants (K₀ : Set ℂ) (hK₀ : IsCompact K₀)
    (hD : K₀ ⊆ compactReturnDomain) {T β M : ℝ} (hT : 0 < T) (hβ : 0 < β) (hM : 1 ≤ M) :
    ∃ (N C A : ℝ) (next : ℂ → ℂ), 2 ≤ N ∧ 0 < C ∧ 0 < A ∧
      ∀ ρ : ℝ, N ≤ ρ → ∀ x : ℂ, OrdinaryUpperEntrance x →
        upperEnergy x ∈ upperParameterDomain →
        (∀ t ∈ Icc (0 : ℝ) T,
          affineSchwarzClock (upperEnergy x) (x / (ρ : ℂ)) t ∈ schwarzImage) →
        (∀ t ∈ Icc (0 : ℝ) T, inverseSlowS (upperEnergy x) (x / (ρ : ℂ)) t ∈ K₀) →
        (∀ t ∈ Icc (0 : ℝ) T,
          1 ≤ ‖inverseSlowZ (upperEnergy x) (x / (ρ : ℂ)) t‖ ∧
          ‖inverseSlowZ (upperEnergy x) (x / (ρ : ℂ)) t‖ ≤ M ∧
          (inverseSlowZ (upperEnergy x) (x / (ρ : ℂ)) t).im ≤ -β) →
        (∀ k ≤ macroCount T ρ, OrdinaryUpperEntrance (compactOrbit next x k) ∧
          ‖compactScaledState ρ (compactOrbit next x k) -
            inverseSlowState (upperEnergy x) (x / (ρ : ℂ)) ((k : ℝ) / ρ)‖ ≤ A / ρ) ∧
        (∀ k < macroCount T ρ,
          ActualCompactStep C (compactOrbit next x k) (compactOrbit next x (k + 1))) := by
  obtain ⟨r₀, hr₀, K, hK, hConv, hKD, hTube⟩ := exists_convex_energy_tube K₀ hK₀ hD
  let r := min r₀ (min (1 / 2) (β / 2))
  have hr : 0 < r := lt_min hr₀ (lt_min (by norm_num) (half_pos hβ))
  have hr₀' : r ≤ r₀ := min_le_left _ _
  have hr1 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrβ : r ≤ β / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N, C, A, next, hN, hC, hA, hBoot⟩ :=
    exists_actual_model_bootstrap_constants K hK hKD hConv hT hβ hM hr hr1 hrβ
  refine ⟨N, C, A, next, hN, hC, hA, ?_⟩
  intro ρ hρ x hOrd hs hPath hS hZ
  have hz : x / (ρ : ℂ) ≠ 0 := by
    have hh := (hZ 0 ⟨le_rfl, hT.le⟩).1
    rw [inverseSlowZ_initial hs] at hh
    exact norm_pos_iff.mp (by linarith : 0 < ‖x / (ρ : ℂ)‖)
  apply hBoot ρ hρ (inverseSlowState (upperEnergy x) (x / (ρ : ℂ)))
  · intro t ht
    have hd := inverseSlowState_hasDerivAt hs hz (hPath t ht)
    rw [globalSlowField_eq_local (compactReturnDomain_subset (hD (hS t ht)))] at hd
    exact hd.hasDerivWithinAt
  · intro t ht s hNear
    exact hTube _ (hS t ht) s (hNear.trans hr₀')
  · exact hZ
  · exact hOrd
  · rw [inverseSlowState_initial hs]
    rfl

def referenceRescale (ν : ℝ) (y : PrefixState) : PrefixState := slowState (y 0) (y 1 / (ν : ℂ))

lemma referenceRescale_actual {ν ρ : ℝ} (_hν : 0 < ν) (_hρ : 0 < ρ) (x : ℂ) :
    compactScaledState (ν * ρ) x = referenceRescale ν (compactScaledState ρ x) := by
  ext i
  fin_cases i
  · rfl
  · change x / ((ν * ρ : ℝ) : ℂ) = (x / (ρ : ℂ)) / (ν : ℂ)
    push_cast
    ring

lemma affine_clock_reference_rescale {ν : ℝ} (hν : 0 < ν) {s z : ℂ}
    (hs : s ∈ upperParameterDomain) (hz : z ≠ 0) (t : ℝ) :
    affineSchwarzClock s (z / (ν : ℂ)) (t / ν) = affineSchwarzClock s z t := by
  have hνn : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hJ := globalOriginalJ_ne_zero hs
  dsimp [affineSchwarzClock, flowProduct]
  push_cast
  field_simp [hνn, hJ, hz]

lemma inverse_state_reference_rescale {ν : ℝ} (hν : 0 < ν) {s z : ℂ}
    (hs : s ∈ upperParameterDomain) (hz : z ≠ 0) (t : ℝ) :
    inverseSlowState s (z / (ν : ℂ)) (t / ν) = referenceRescale ν (inverseSlowState s z t) := by
  ext i
  fin_cases i
  · change schwarzInverse (affineSchwarzClock s (z / (ν : ℂ)) (t / ν)) =
      schwarzInverse (affineSchwarzClock s z t)
    rw [affine_clock_reference_rescale hν hs hz]
  · change flowProduct s (z / (ν : ℂ)) /
      globalOriginalJ (inverseSlowS s (z / (ν : ℂ)) (t / ν)) =
      (flowProduct s z / globalOriginalJ (inverseSlowS s z t)) / (ν : ℂ)
    simp only [inverseSlowS, affine_clock_reference_rescale hν hs hz, flowProduct]
    ring

lemma referenceRescale_error_dominates {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (y z : PrefixState) : ‖y - z‖ ≤ ‖referenceRescale ν y - referenceRescale ν z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  fin_cases i
  · exact norm_le_pi_norm (referenceRescale ν y - referenceRescale ν z) 0
  · have hh := norm_le_pi_norm (referenceRescale ν y - referenceRescale ν z) 1
    change ‖y 1 / (ν : ℂ) - z 1 / (ν : ℂ)‖ ≤ _ at hh
    rw [← sub_div, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hν] at hh
    have hb := (div_le_iff₀ hν).mp hh
    have hm := mul_le_of_le_one_left (norm_nonneg (referenceRescale ν y - referenceRescale ν z)) hν1
    change ‖y 1 - z 1‖ ≤ _
    linarith

lemma macroCount_reference_rescale {ν : ℝ} (hν : 0 < ν) (T ρ : ℝ) :
    macroCount (T / ν) (ν * ρ) = macroCount T ρ := by
  unfold macroCount
  congr 1
  field_simp [hν.ne']

/-- Small fixed margins use an explicit auxiliary scale and return to the original rho. -/
theorem exists_actual_inverse_clock_rescaled_constants (K₀ : Set ℂ) (hK₀ : IsCompact K₀)
    (hD : K₀ ⊆ compactReturnDomain) {T β M ν : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hM : 1 ≤ M) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ (N C A : ℝ) (next : ℂ → ℂ), 2 ≤ N ∧ 0 < C ∧ 0 < A ∧
      ∀ ρ : ℝ, N ≤ ρ → ∀ x : ℂ, OrdinaryUpperEntrance x →
        upperEnergy x ∈ upperParameterDomain →
        (∀ t ∈ Icc (0 : ℝ) T,
          affineSchwarzClock (upperEnergy x) (x / (ρ : ℂ)) t ∈ schwarzImage) →
        (∀ t ∈ Icc (0 : ℝ) T, inverseSlowS (upperEnergy x) (x / (ρ : ℂ)) t ∈ K₀) →
        (∀ t ∈ Icc (0 : ℝ) T,
          ν ≤ ‖inverseSlowZ (upperEnergy x) (x / (ρ : ℂ)) t‖ ∧
          ‖inverseSlowZ (upperEnergy x) (x / (ρ : ℂ)) t‖ ≤ M ∧
          (inverseSlowZ (upperEnergy x) (x / (ρ : ℂ)) t).im ≤ -β) →
        (∀ k ≤ macroCount T ρ, OrdinaryUpperEntrance (compactOrbit next x k) ∧
          ‖compactScaledState ρ (compactOrbit next x k) -
            inverseSlowState (upperEnergy x) (x / (ρ : ℂ)) ((k : ℝ) / ρ)‖ ≤ A / ρ) ∧
        (∀ k < macroCount T ρ,
          ActualCompactStep C (compactOrbit next x k) (compactOrbit next x (k + 1))) := by
  have hMν : 1 ≤ M / ν := (le_div_iff₀ hν).mpr (by linarith)
  obtain ⟨N₀, C, A₀, next, hN₀, hC, hA₀, hBoot⟩ :=
    exists_actual_inverse_clock_constants K₀ hK₀ hD (div_pos hT hν) (div_pos hβ hν) hMν
  let N := max 2 (N₀ / ν)
  refine ⟨N, C, A₀ / ν, next, le_max_left _ _, hC, div_pos hA₀ hν, ?_⟩
  intro ρ hN x hOrd hs hPath hS hZ
  have hρ : 0 < ρ := by have hh := (le_max_left 2 _).trans hN; linarith
  have hσ : N₀ ≤ ν * ρ := by
    have hh := (div_le_iff₀ hν).mp ((le_max_right 2 (N₀ / ν)).trans hN)
    nlinarith
  have hz : x / (ρ : ℂ) ≠ 0 := by
    have hh := (hZ 0 ⟨le_rfl, hT.le⟩).1
    rw [inverseSlowZ_initial hs] at hh
    exact norm_pos_iff.mp (by linarith)
  have hScale : x / ((ν * ρ : ℝ) : ℂ) = (x / (ρ : ℂ)) / (ν : ℂ) := by
    push_cast
    ring
  have hTime (t : ℝ) : ν * t / ν = t := by field_simp [hν.ne']
  have hOldTime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T / ν)) : ν * t ∈ Icc (0 : ℝ) T := by
    refine ⟨mul_nonneg hν.le ht.1, ?_⟩
    have hh := (le_div_iff₀ hν).mp ht.2
    nlinarith
  have hClock (t : ℝ) :
      affineSchwarzClock (upperEnergy x) (x / ((ν * ρ : ℝ) : ℂ)) t =
        affineSchwarzClock (upperEnergy x) (x / (ρ : ℂ)) (ν * t) := by
    rw [hScale]
    simpa only [hTime] using affine_clock_reference_rescale hν hs hz (ν * t)
  have hState (t : ℝ) :
      inverseSlowState (upperEnergy x) (x / ((ν * ρ : ℝ) : ℂ)) t =
        referenceRescale ν (inverseSlowState (upperEnergy x) (x / (ρ : ℂ)) (ν * t)) := by
    rw [hScale]
    simpa only [hTime] using inverse_state_reference_rescale hν hs hz (ν * t)
  have hSaux (t : ℝ) : inverseSlowS (upperEnergy x) (x / ((ν * ρ : ℝ) : ℂ)) t =
      inverseSlowS (upperEnergy x) (x / (ρ : ℂ)) (ν * t) :=
    congrArg (fun y : PrefixState => y 0) (hState t)
  have hZaux (t : ℝ) : inverseSlowZ (upperEnergy x) (x / ((ν * ρ : ℝ) : ℂ)) t =
      inverseSlowZ (upperEnergy x) (x / (ρ : ℂ)) (ν * t) / (ν : ℂ) :=
    congrArg (fun y : PrefixState => y 1) (hState t)
  have hAux := hBoot (ν * ρ) hσ x hOrd hs
    (fun t ht => by rw [hClock]; exact hPath _ (hOldTime t ht))
    (fun t ht => by rw [hSaux]; exact hS _ (hOldTime t ht))
    (fun t ht => ?_)
  · rw [macroCount_reference_rescale hν] at hAux
    refine ⟨?_, hAux.2⟩
    intro k hk
    have hp := hAux.1 k hk
    have hCmp := referenceRescale_error_dominates hν hν1
      (compactScaledState ρ (compactOrbit next x k))
      (inverseSlowState (upperEnergy x) (x / (ρ : ℂ)) ((k : ℝ) / ρ))
    rw [← referenceRescale_actual hν hρ, ← inverse_state_reference_rescale hν hs hz] at hCmp
    have hGrid : (k : ℝ) / ρ / ν = (k : ℝ) / (ν * ρ) := by ring
    rw [hGrid, ← hScale] at hCmp
    refine ⟨hp.1, (hCmp.trans hp.2).trans_eq ?_⟩
    ring
  · have hp := hZ _ (hOldTime t ht)
    rw [hZaux, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hν, div_ofReal_im]
    refine ⟨(le_div_iff₀ hν).mpr (by linarith [hp.1]),
      div_le_div_of_nonneg_right hp.2.1 hν.le, ?_⟩
    exact (div_le_div_of_nonneg_right hp.2.2 hν.le).trans_eq (by ring)

/-- The actual shadow gives a whole corrected-Q budget,
with no reset or bare-Q conservation claim. -/
lemma actual_clock_shadow_correctedQ {T C A ν ρ : ℝ} (hC : 0 ≤ C)
    (hν : 0 < ν) (hρ : 0 < ρ) (hLarge : 2 * A ≤ ν * ρ)
    (next : ℂ → ℂ) (x : ℂ) (W : ℕ → PrefixState) (m : ℕ) (hm : (m : ℝ) ≤ T * ρ)
    (hModel : ∀ k ≤ m, ν ≤ ‖W k 1‖)
    (hShadow : ∀ k ≤ m, ‖compactScaledState ρ (compactOrbit next x k) - W k‖ ≤ A / ρ)
    (hSteps : ∀ k < m, ActualCompactStep C (compactOrbit next x k)
      (compactOrbit next x (k + 1))) :
    (∀ k ≤ m, ν * ρ / 2 ≤ ‖compactOrbit next x k‖) ∧
      ∀ k ≤ m, ‖correctedCompactQ (compactOrbit next x) k -
        correctedCompactQ (compactOrbit next x) 0‖ ≤ 4 * T * C / (ν ^ 2 * ρ) := by
  have hNorm (k : ℕ) (hk : k ≤ m) : ν * ρ / 2 ≤ ‖compactOrbit next x k‖ := by
    have hErr := (norm_le_pi_norm
      (compactScaledState ρ (compactOrbit next x k) - W k) 1).trans (hShadow k hk)
    change ‖compactOrbit next x k / (ρ : ℂ) - W k 1‖ ≤ A / ρ at hErr
    have hh := norm_le_norm_add_norm_sub (compactOrbit next x k / (ρ : ℂ)) (W k 1)
    rw [norm_sub_rev] at hh
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ] at hh
    have hErr' : ‖W k 1 - compactOrbit next x k / (ρ : ℂ)‖ ≤ A / ρ := by
      rwa [norm_sub_rev]
    have hb : ν ≤ ‖compactOrbit next x k‖ / ρ + A / ρ := by linarith [hModel k hk]
    have hp := mul_le_mul_of_nonneg_right hb hρ.le
    field_simp [hρ.ne'] at hp
    nlinarith
  refine ⟨hNorm, ?_⟩
  intro k hk
  have hkσ : (k : ℝ) ≤ (T / ν) * (ν * ρ) := by
    have hh := (Nat.cast_le.mpr hk).trans hm
    convert hh using 1
    field_simp [hν.ne']
  have hQ := finite_correctedQ_scaled_budget hC (mul_pos hν hρ) (compactOrbit next x) k hkσ
    (fun j hj => hSteps j (by omega)) (fun j hj => hNorm j (by omega))
  convert hQ using 1
  field_simp [hν.ne', hρ.ne']

end WP.Analysis.PainleveClockBootstrap
