import Papers.WP.Proof.Spectral.Cusps.ActualShortPantsPositiveCount
import Papers.WP.Proof.Spectral.Cusps.ActualManyResidualWPAllGenus
import Papers.WP.Proof.Spectral.ManyEigenvaluesTransfer

/-! Actual positive-spectrum consequences of the original pants count.
The strict and inclusive windows use the same full multiplicity measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

universe u v w z

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.External WP.External.HyperbolicPacking WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortFillingGeometry WP.Geometry.HyperbolicModel
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.ShortCurves WP.V5.Stage1.CriticalMatching WP.Spectral

private theorem one_forty_eighth_lt_collar : (1/48 : ℝ) < 2 * Real.arsinh 1 := by
  have hS : (1:ℝ) ≤ Real.sqrt (1 + 1^2) := Real.le_sqrt_of_sq_le (by norm_num)
  have hA : Real.log 2 ≤ Real.arsinh 1 := by
    unfold Real.arsinh
    exact Real.log_le_log (by norm_num) (by linarith)
  linarith [Real.log_two_gt_d9]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}

section Observable
variable {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W)

/-- The exact positive subquarter spectral measure of the actual
complete Laplacian, with its full multiplicity. -/
def sourcePositiveLowMeasure (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) :
    Measure ActualOperator.LowEnergy :=
  if hs : WP.Stable g n then ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
    (hG g n hs X) else 0

local instance positiveLowEnergyLocallyCompact : LocallyCompactSpace ActualOperator.LowEnergy :=
  isLocallyClosed_Ico.locallyCompactSpace

theorem measurable_sourcePositiveLowMeasure_real
    (Reg : SpectralClassicalRegularity W hG)
    (g n : ℕ) (S : Set ActualOperator.LowEnergy) (hS : MeasurableSet S) :
    Measurable (fun X => (sourcePositiveLowMeasure W hG g n X S).toReal) := by
  by_cases hs : WP.Stable g n
  · have h := ((WP.Probability.pointMeasure_borel_eval_measurable hS).ennreal_toReal).comp
      (Reg.lowMeasurable g n hs)
    change Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
        (hG g n hs X) S).toReal) at h
    simpa only [sourcePositiveLowMeasure,dite_eq_left hs] using h
  · simp [sourcePositiveLowMeasure,hs]

theorem source_residual_le_strict_positive_count
    (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (e : ℝ) :
    sourceResidualPantsCount W hG g n X e ≤
      (sourcePositiveLowMeasure W hG g n X {x | x.val < e}).toReal := by
  by_cases hs : WP.Stable g n
  · rw [sourceResidualPantsCount,sourcePositiveLowMeasure,dite_eq_left hs,dite_eq_left hs]
    let Δ := (sourceLift W g n hs X).group
    let D := (literalCuspData W hG).atlas g n hs X
    have hFin : ActualOperator.lowEnergyMeasure Δ (hG g n hs X) {x | x.val < e} ≠ ⊤ :=
      ne_top_of_le_ne_top (actualLowMeasure_window_lt_top Δ (hG g n hs X) e).ne
        (measure_mono (fun x hx => (show x.val < e from hx).le))
    exact ENNReal.toReal_mono hFin (residualLowMeasure_le_total Δ D (hG g n hs X) _)
  · simp [sourceResidualPantsCount,sourcePositiveLowMeasure,hs]

end Observable

variable (T : MulticurveTopology.{u, v, w, z} G H)
  (RG : MulticurveRestrictionGeometry G H T) (C : CollarGeometry G H T)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W)

include RG C Cuts in
theorem source_original_pants_trial_positive_count
    {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (hL : 0 < L) (hLsmall : L ≤ 1 / 48) :
    ((planarCuspCount T X 2 L - 1 : ℕ) : ℝ) ≤
      (sourcePositiveLowMeasure W hG g n X {x | x.val ≤ 6*L}).toReal := by
  let l := sourceLift W g n hs X
  obtain ⟨F,hS,hD,z,hz,hLen,hType,hDis⟩ :=
    original_short_pants_actual_cut_family T RG C AC Cuts X l L
      (hLsmall.trans_lt one_forty_eighth_lt_collar)
  have h := actual_short_pants_positive_count_ge_of_type l.group (measure_ne_top _ _) F hS hD
    z hz L hL hLsmall hLen hType hDis (hG g n hs X)
  have hh := actualLowMeasure_window_lt_top l.group (hG g n hs X) (6*L)
  rw [sourcePositiveLowMeasure,dite_eq_left hs]
  simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hh.ne h

include RG C Cuts in
/-- The original fixed-threshold (14.11), for the strict full positive
window and the printed constant ε²/576. -/
theorem wp_many_small_positive_fixed_threshold
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (e : ℝ) (he : 0 < e) (heq : e < 1 / 4) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | (e^2/576)*WP.pantsScale g (n g) ≤
        (sourcePositiveLowMeasure W hG g (n g) X {x | x.val < e}).toReal}) atTop (𝓝 1) := by
  let L := e/12
  have hL : 0 < L := by positivity
  have hLsmall : L ≤ 1/48 := by dsimp [L]; linarith
  have hq : 6*L < e := by dsimp [L]; linarith
  have hKnown := fixed_pants_minus_one_probability P G H T C MI n hn L hL
    (hLsmall.trans_lt one_forty_eighth_lt_collar)
  have hProb := wpProbability_eventually_probability P G n
    ((fast_cusps_eventually_two n hn).mono fun _ h => by omega)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hKnown tendsto_const_nhds ?_ ?_
  · filter_upwards [hProb,eventually_ge_atTop (2:ℕ)] with g hP hg
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hP
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    apply measureReal_mono _ (measure_ne_top _ _)
    intro X hX
    change WP.pantsScale g (n g) * L^2/4 ≤ ((H.pantsCount X L - 1 : ℕ) : ℝ) at hX
    rw [← original_planar_pants_count_eq_positive_genus T (by omega) X L] at hX
    have hK := source_original_pants_trial_positive_count T RG C AC Cuts W hG hs X L hL hLsmall
    have hFin : sourcePositiveLowMeasure W hG g (n g) X {x | x.val < e} ≠ ⊤ := by
      rw [sourcePositiveLowMeasure,dite_eq_left hs]
      let Δ := (sourceLift W g (n g) hs X).group
      exact ne_top_of_le_ne_top (actualLowMeasure_window_lt_top Δ (hG g (n g) hs X) e).ne
        (measure_mono (fun x hx => (show x.val < e from hx).le))
    have hMon := ENNReal.toReal_mono hFin
      (measure_mono (μ := sourcePositiveLowMeasure W hG g (n g) X)
        (show {x : ActualOperator.LowEnergy | x.val ≤ 6 * L} ⊆ {x | x.val < e}
          from fun _ hx => (show _ ≤ _ from hx).trans_lt hq))
    exact (show (e^2/576)*WP.pantsScale g (n g) = WP.pantsScale g (n g)*L^2/4 by dsimp [L]; ring)
      ▸ (hX.trans (hK.trans hMon))
  · filter_upwards [hProb] with g hP
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hP
    calc
      _ ≤ (wpProbability G g (n g)).real univ :=
        measureReal_mono (subset_univ _) (measure_ne_top _ _)
      _ = 1 := probReal_univ

include RG C Cuts in
/-- The shrinking-window branch, written in its exact rank form:
the j-th positive eigenvalue exists below the bound precisely when
the inclusive full multiplicity is at least j. -/
theorem wp_many_small_positive_shrinking_rank
    (MI : MirzakhaniIntegration G H T) (n j : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (hj : Tendsto j atTop atTop)
    (hSmall : Tendsto (fun g => (j g : ℝ) / WP.pantsScale g (n g)) atTop (𝓝 0)) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | (j g : ℝ) ≤ (sourcePositiveLowMeasure W hG g (n g) X
        {x | x.val ≤ 12 * Real.sqrt ((j g : ℝ) / WP.pantsScale g (n g))}).toReal})
      atTop (𝓝 1) := by
  let q := fun g => WP.pantsScale g (n g)
  let L := fun g => 2*Real.sqrt ((j g:ℝ)/q g)
  let S (g : ℕ) : Set ActualOperator.LowEnergy := {x | x.val ≤ 6*L g}
  let A (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | (j g:ℝ) ≤ (sourcePositiveLowMeasure W hG g (n g) X (S g)).toReal}
  let K (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | j g + 1 ≤ H.pantsCount X (L g)}
  have hK (g : ℕ) : MeasurableSet (K g) :=
    measurableSet_le measurable_const (H.measurable_pantsCount (L g))
  have hq : ∀ᶠ g in atTop, 0 < q g := (pantsScale_tendsto_atTop n hn).eventually_gt_atTop 0
  have hj1 := hj.eventually_ge_atTop 1
  have hL : Tendsto L atTop (𝓝 0) := many_eigenvalue_length_tendsto_zero j q hSmall
  have hLp : ∀ᶠ g in atTop, 0 < L g := by
    filter_upwards [hq,hj1] with g hq' hj'
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr
      (div_pos (by exact_mod_cast (show 0 < j g by omega)) hq'))
  have hExact : ∀ᶠ g in atTop, q g * L g ^ 2 = 4*j g :=
    hq.mono fun g hg => many_eigenvalue_count_scale (j g) (q g) hg
  have hScale : Tendsto (fun g => q g*L g^2) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.comp hj).const_mul_atTop (by norm_num : (0:ℝ) < 4)).congr'
      (hExact.mono fun _ h => h.symm)
  have hRel := WP.RandomGeometry.pants_concentration P G H T C MI n hn L hLp hL hScale
    (1/2) (by norm_num)
  have hRel' : Tendsto (fun g => (wpProbability G g (n g)).real
      {X | (1/2:ℝ) ≤ |(H.pantsCount X (L g):ℝ)/(4*j g)-1|}) atTop (𝓝 0) := by
    apply hRel.congr'
    filter_upwards [hExact] with g hg
    rw [show WP.pantsScale g (n g)*L g^2 = 4*j g from hg]
  have hProb := wpProbability_eventually_probability P G n
    ((fast_cusps_eventually_two n hn).mono fun _ h => by omega)
  have hCount := probability_one_of_relative_count (fun g => wpProbability G g (n g)) hProb
    (fun g X => H.pantsCount X (L g)) j K hK hj1 hRel'
    (Eventually.of_forall (fun _ _ h => h))
  have hMain := tendsto_of_tendsto_of_tendsto_of_le_of_le' hCount
    (tendsto_const_nhds (x := (1 : ℝ))) (f := fun g => (wpProbability G g (n g)).real (A g)) ?_ ?_
  · apply hMain.congr'
    filter_upwards [] with g
    have hSix : 6*L g = 12*Real.sqrt ((j g:ℝ)/q g) := by dsimp [L]; ring
    simp only [A,S,q,hSix]
  · filter_upwards [hProb, hLp, eventually_ge_atTop (2:ℕ),
      hL.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/48))] with g hP hLp hg hLsmall
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hP
    apply measureReal_mono _ (measure_ne_top _ _)
    intro X hX
    have hN : j g ≤ H.pantsCount X (L g) - 1 := by
      change j g + 1 ≤ H.pantsCount X (L g) at hX
      omega
    have hJ : (j g:ℝ) ≤ ((H.pantsCount X (L g) - 1 : ℕ):ℝ) := by exact_mod_cast hN
    rw [← original_planar_pants_count_eq_positive_genus T (by omega) X (L g)] at hJ
    exact hJ.trans (source_original_pants_trial_positive_count T RG C AC Cuts W hG
      (by unfold WP.Stable; omega) X (L g) hLp hLsmall.le)
  · filter_upwards [hProb] with g hP
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hP
    calc
      _ ≤ (wpProbability G g (n g)).real univ :=
        measureReal_mono (subset_univ _) (measure_ne_top _ _)
      _ = 1 := probReal_univ

include RG C Cuts in
/-- The original uniform all-genus (14.12) from the actual positive
min–max trial and the fixed- and varying-genus pants laws. -/
theorem wp_many_small_positive_original_all_genera
    (MI : MirzakhaniIntegration G H T) (a : ℝ) (ha : 0 < a) (e : ℝ) (he : 0 < e)
    (heq : e < 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ gs ns : ℕ → ℕ, Tendsto ns atTop atTop →
      (∀ᶠ i in atTop, (gs i : ℝ) ≤ a * ns i) →
      Tendsto (fun i => (wpProbability G (gs i) (ns i)).real
        {X | c * (2 * (gs i : ℝ) + ns i - 2) ≤
          (sourcePositiveLowMeasure W hG (gs i) (ns i) X {x | x.val < e}).toReal}) atTop (𝓝 1) := by
  let L := e / 12
  have hL : 0 < L := by positivity
  have hLsmall : L ≤ 1 / 48 := by dsimp [L]; linarith
  have hq : 6 * L < e := by dsimp [L]; linarith
  refine wp_pants_lower_bound_all_genera T RG C MI L hL
    (hLsmall.trans_lt one_forty_eighth_lt_collar)
    (fun g n X => (sourcePositiveLowMeasure W hG g n X {x | x.val < e}).toReal) ?_ a ha
  intro g n hs X
  have hK := source_original_pants_trial_positive_count T RG C AC Cuts W hG hs X L hL hLsmall
  have hFin : sourcePositiveLowMeasure W hG g n X {x | x.val < e} ≠ ⊤ := by
    rw [sourcePositiveLowMeasure, dite_eq_left hs]
    let Δ := (sourceLift W g n hs X).group
    exact ne_top_of_le_ne_top (actualLowMeasure_window_lt_top Δ (hG g n hs X) e).ne
      (measure_mono (fun x hx => (show x.val < e from hx).le))
  exact hK.trans (ENNReal.toReal_mono hFin (measure_mono (fun x hx =>
    (show x.val ≤ 6 * L from hx).trans_lt hq)))

end WP.V5.Spectral.ShortPantsResidual
