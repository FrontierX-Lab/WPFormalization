import Papers.WP.Proof.Spectral.Cusps.ActualShortPantsPositiveWP
import Papers.WP.Proof.Spectral.PantsScaleGrowth

/-! The original Shen--Wu length on the same WP pants count, and the
first positive eigenvalue of the actual quotient Laplacian. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.External WP.External.HyperbolicPacking WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortFillingGeometry WP.Geometry.HyperbolicModel WP.RandomGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.Spectral WP.V5.Task2.ShortCurves

private theorem shenWu_length_positive (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) :
    ∀ᶠ g in atTop, 0 < shenWuLength n g := by
  filter_upwards [fast_cusps_eventually_two n hn, eventually_ge_atTop 1] with g hn2 hg
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hn0 : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
  exact Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hg0) hn0)

/-- The original length has diverging truncated pants intensity in the
full fast-cusp range. The bound remains uniform at unbounded density. -/
theorem shenWu_length_pants_intensity_tendsto (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) :
    Tendsto (fun g => WP.pantsScale g (n g) * (shenWuLength n g) ^ 2) atTop atTop := by
  let a : ℝ := 64 * Real.pi ^ 2
  let d (g : ℕ) := Real.sqrt (g : ℝ) / (n g : ℝ) + (Real.sqrt (g : ℝ))⁻¹
  have hsmall : Tendsto (fun g : ℕ => Real.sqrt (g : ℝ) / (n g : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hn
  have hroot : Tendsto (fun g : ℕ => Real.sqrt (g : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d, zero_add, Pi.inv_apply] using hsmall.add hroot.inv_tendsto_atTop
  have hdp : ∀ᶠ g in atTop, d g ∈ Ioi 0 := by
    filter_upwards [eventually_ge_atTop 1] with g hg
    have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    exact add_pos_of_nonneg_of_pos (by positivity) (inv_pos.mpr (Real.sqrt_pos.mpr hg0))
  have hInv : Tendsto (fun g => (d g)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hd, hdp⟩)
  have hprod := hInv.const_mul_atTop (show 0 < a⁻¹ by positivity)
  apply tendsto_atTop_mono' atTop _ hprod
  filter_upwards [eventually_ge_atTop 1, fast_cusps_eventually_two n hn] with g hg hn2
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hn0 : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
  have hs := Real.sqrt_pos.mpr hg0
  have hd' : d g = ((g : ℝ) + n g) / ((n g : ℝ) * Real.sqrt g) := by
    dsimp [d]
    field_simp [hs.ne', hn0.ne']
    nlinarith [Real.sq_sqrt hg0.le]
  have hLsq : shenWuLength n g ^ 2 = Real.sqrt (g : ℝ) / (n g : ℝ) :=
    Real.sq_sqrt (by positivity)
  calc
    a⁻¹ * (d g)⁻¹ = ((n g : ℝ)^2 / (a * ((g : ℝ) + n g))) * (shenWuLength n g)^2 := by
      rw [hd', hLsq]
      field_simp [show a ≠ 0 by positivity, hn0.ne', show (g : ℝ) + n g ≠ 0 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pantsScale_lower g (n g) hg hn2) (sq_nonneg _)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

include T C MI in
/-- At the original Shen--Wu cutoff the true short-pants count exceeds
every fixed count with probability tending to one. -/
theorem wp_shenWu_length_pants_at_least (k : ℕ) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | k ≤ H.pantsCount X (shenWuLength n g)}) atTop (𝓝 1) := by
  let L := shenWuLength n
  let q (g : ℕ) := WP.pantsScale g (n g) * (L g)^2
  have hq := shenWu_length_pants_intensity_tendsto n hn
  have hP := wpProbability_eventually_probability P G n
    ((fast_cusps_eventually_two n hn).mono fun _ h => by omega)
  have hrel := pants_concentration P G H T C MI n hn L (shenWu_length_positive n hn)
    (shenWuLength_tendsto_zero n hn) hq (1 / 2) (by norm_num)
  apply probability_one_of_bad_event (fun g => wpProbability G g (n g)) hP
    (fun g => {X | k ≤ H.pantsCount X (L g)}) _
    (fun g => measurableSet_le measurable_const (H.measurable_pantsCount (L g))) hrel
  filter_upwards [hq.eventually_ge_atTop (2 * ((k : ℝ) + 1))] with g hqg
  intro X hX
  change ¬ (1 / 2 : ℝ) ≤ |(H.pantsCount X (L g) : ℝ) / q g - 1| at hX
  have hqpos : 0 < q g := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb := (abs_lt.mp (lt_of_not_ge hX)).1
  apply (Nat.cast_le (α := ℝ)).mp
  have hdiv : 1 / 2 < (H.pantsCount X (L g) : ℝ) / q g := by linarith
  have hcount := (lt_div_iff₀ hqpos).mp hdiv
  linarith

include T C MI in
/-- The exact registered external Shen--Wu statement follows from the
original paper's proved concentration and actual adjacent-volume ratio. -/
theorem original_shenWuPantsBound : ShenWuPantsBound H where
  probability_liminf n hn := by
    rw [(wp_shenWu_length_pants_at_least T C MI 1 n hn).liminf_eq,
      (geometric_discrete_ratio_tendsto_one P G n (fast_cusps_eventually_two n hn)).liminf_eq]

variable {A : AmbientRealization H} (RG : MulticurveRestrictionGeometry G H T)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)

/-- The spectrum event uses the literal discrete eigenspace of the
closed Laplacian on the original WP sample. -/
def sourceHasPositiveEigenvalueBelow (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (e : ℝ) : Prop :=
  if hs : WP.Stable g n then
    ∃ lam ∈ Ioo (0 : ℝ) e,
      IsEigenvalue (ActualOperator.laplacian (sourceLift W g n hs X).group (hG g n hs X)) lam
  else False

include RG C Cuts in
/-- The original two-pants trial supplies an eigenvalue of the physical
closed operator, in a strictly positive interval with the exact cutoff. -/
theorem source_two_short_pants_actual_eigenvalue
    {g n : ℕ} (hs : WP.Stable g n) (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (hL : 0 < L) (hSmall : L ≤ 1 / 48) (hPants : 2 ≤ H.pantsCount X L) :
    ∃ lam ∈ Ioc (0 : ℝ) (6 * L),
      IsEigenvalue (ActualOperator.laplacian (sourceLift W g n hs X).group (hG g n hs X)) lam := by
  have hN : 1 ≤ (planarCuspCount T X 2 L - 1 : ℕ) := by
    rw [original_planar_pants_count_eq_positive_genus T hg]
    omega
  have hcount := source_original_pants_trial_positive_count T RG C AC Cuts W hG hs X L hL hSmall
  have hpos : 0 < (sourcePositiveLowMeasure W hG g n X {x | x.val ≤ 6 * L}).toReal :=
    lt_of_lt_of_le (by exact_mod_cast (show 0 < planarCuspCount T X 2 L - 1 by omega)) hcount
  rw [sourcePositiveLowMeasure, dite_eq_left hs] at hpos
  let Γ := (sourceLift W g n hs X).group
  let graph := hG g n hs X
  have hf := actualWindowEnergies_finite Γ graph (6 * L)
  have hne : hf.toFinset.Nonempty := by
    by_contra hnEmpty
    have hempty : hf.toFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnEmpty
    rw [actualLowMeasure_window_finset_sum Γ graph (6 * L) hf.toFinset
      (fun _ => hf.mem_toFinset), hempty, Finset.sum_empty, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨lam, hlam⟩ := hne
  obtain ⟨h0, hle, hEig⟩ := hf.mem_toFinset.mp hlam
  exact ⟨lam.val, ⟨h0, hle⟩, hEig⟩

include RG C Cuts MI in
/-- Corollary 14.1 on the original WP surfaces and actual Laplacian.
The same shrinking short pants give the genuine physical trial spaces. -/
theorem wp_vanishing_spectral_gap_original
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (e : ℝ) (he : 0 < e) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | sourceHasPositiveEigenvalueBelow T AC W hG g (n g) X e}) atTop (𝓝 1) := by
  let L := shenWuLength n
  have hcounts := wp_shenWu_length_pants_at_least T C MI 2 n hn
  have hL := shenWuLength_tendsto_zero n hn
  have hL6 : Tendsto (fun g => 6 * L g) atTop (𝓝 0) := by simpa [L] using hL.const_mul 6
  have hP := wpProbability_eventually_probability P G n
    ((fast_cusps_eventually_two n hn).mono fun _ h => by omega)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcounts tendsto_const_nhds ?_ ?_
  · filter_upwards [hP, eventually_ge_atTop (2 : ℕ), shenWu_length_positive n hn,
      hL.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48)),
      hL6.eventually (gt_mem_nhds he)] with g hProb hg hLg hLsmall h6e
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hProb
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    apply measureReal_mono _ (measure_ne_top _ _)
    intro X hX
    obtain ⟨lam, hLam, hEig⟩ := source_two_short_pants_actual_eigenvalue T C RG AC Cuts W hG
      hs (by omega) X (L g) hLg hLsmall.le hX
    change sourceHasPositiveEigenvalueBelow T AC W hG g (n g) X e
    rw [sourceHasPositiveEigenvalueBelow, dite_eq_left hs]
    exact ⟨lam, ⟨hLam.1, hLam.2.trans_lt h6e⟩, hEig⟩
  · filter_upwards [hP] with g hProb
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hProb
    calc
      _ ≤ (wpProbability G g (n g)).real univ :=
        measureReal_mono (subset_univ _) (measure_ne_top _ _)
      _ = 1 := probReal_univ

end WP.V5.Spectral.ShortPantsResidual
