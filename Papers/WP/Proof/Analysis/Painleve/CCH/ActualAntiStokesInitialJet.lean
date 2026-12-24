import Papers.WP.Proof.Analysis.Painleve.CCH.ActualTwoSectorStokes

/-! Quantitative boundary amplitude jets of the unchanged actual upper PI
solution. The derivative estimate is transported from actual interior germs
using the already proved ordinary regularity of each boundary point. -/
noncomputable section
namespace WP.Analysis.PainleveActualEntry
open Set Filter Complex Metric
open WP.External.PainleveAnalytic
open PainleveBorel PainleveActualTwoSector PainleveCCHActual
open PainleveOrderedJumpActual PainleveSectorStable
open scoped Topology BoundedContinuousFunction

def actualEntryAmplitude (z : ℂ) : ℂ :=
  sqrt z * exp z * (actualNativeSolution .upper z - actualNativeSolution .lower z)

lemma actualEntryAmplitude_eq_stable {R : ℝ} (hR : 0 < R)
    (A : StableSpace .lower R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior .lower R))
    (hh : AnalyticOnNhd ℂ (actualNativeSolution .lower) (stableWedge .lower R))
    (K : ℝ) (heq : ∀ t : ℝ, K ≤ t →
      actualNativeSolution .upper (t : ℂ) = stableNativeCandidate A (t : ℂ))
    {z : ℂ} (hz : z ∈ bridgeDomain .lower R) :
    actualEntryAmplitude z = stableExtend A z := by
  have hga := (stableNativeCandidate_analytic hR hh A ha).mono
    (bridgeDomain_subset_interior .lower hR le_rfl)
  unfold actualEntryAmplitude
  rw [actual_upper_eq_on_lower_bridge hR (stableNativeCandidate A) hga K heq hz]
  exact stableNativeCandidate_difference_amplitude hR A
    (stableInterior_subset .lower R (bridgeDomain_subset_interior .lower hR le_rfl hz))

lemma actualEntryAmplitude_deriv_eq_stable {R : ℝ} (hR : 0 < R)
    (A : StableSpace .lower R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior .lower R))
    (hh : AnalyticOnNhd ℂ (actualNativeSolution .lower) (stableWedge .lower R))
    (K : ℝ) (heq : ∀ t : ℝ, K ≤ t →
      actualNativeSolution .upper (t : ℂ) = stableNativeCandidate A (t : ℂ))
    {z : ℂ} (hz : z ∈ bridgeDomain .lower R) :
    deriv actualEntryAmplitude z = deriv (stableExtend A) z := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(bridgeDomain_isOpen .lower R).mem_nhds hz] with w hw
  exact actualEntryAmplitude_eq_stable hR A ha hh K heq hw

lemma actualEntryAmplitude_boundary_bounds {R D : ℝ} (hR : 0 < R) (hD : 0 ≤ D)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution .lower) (stableWedge .lower R))
    (hp : ∀ z : WedgePoint .lower R, ‖stableLinearPotential .lower z‖ ≤ D / ‖(z : ℂ)‖ ^ 2)
    (A : StableSpace .lower R)
    (ha : AnalyticOnNhd ℂ (stableExtend A) (stableInterior .lower R))
    (hfix : ∀ z, A z = nativeStokesMultiplier + ∫ t : ℝ in Ioi 0, stableKernel A z t)
    (K : ℝ) (heq : ∀ t : ℝ, K ≤ t →
      actualNativeSolution .upper (t : ℂ) = stableNativeCandidate A (t : ℂ))
    {t : ℝ} (ht : R < t) :
    ‖actualEntryAmplitude (-(t : ℂ) * I) - nativeStokesMultiplier‖ ≤
        2 * D * ‖A‖ / t + ‖A‖ ^ 2 / (4 * Real.sqrt t) ∧
      ‖deriv actualEntryAmplitude (-(t : ℂ) * I)‖ ≤
        4 * D * ‖A‖ / t + ‖A‖ ^ 2 / (2 * Real.sqrt t) := by
  have ht0 : 0 < t := hR.trans ht
  let z := ray (sideSign .lower * Real.pi / 2) t
  have hzQ : z ∈ stableWedge .lower R := selectedRay_mem_stableWedge .lower hR ht.le
  have hzn : ‖z‖ = t := originalRay_norm (hR.trans ht).le _
  have hga := (stableNativeCandidate_analytic hR hh A ha).mono
    (bridgeDomain_subset_interior .lower hR le_rfl)
  have hb := actual_upper_lower_boundary_regular hR (stableNativeCandidate A) hga
    (stableNativeCandidate_continuousOn hR hh A) K heq ht
  have hS : z ∈ slitPlane := stableWedge_slit hR hzQ
  have hα : AnalyticAt ℂ actualEntryAmplitude z :=
    ((Complex.differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hS).mul
      analyticAt_id.cexp).mul (hb.1.sub (hh z hzQ))
  have hc : Continuous (fun z : WedgePoint .lower R => actualNativeSolution .lower z) :=
    hh.continuousOn.comp_continuous continuous_subtype_val (fun q => q.property)
  have hval : actualEntryAmplitude z = A ⟨z, hzQ⟩ := by
    unfold actualEntryAmplitude
    rw [hb.2, stableNativeCandidate_difference_amplitude hR A hzQ,
      stableExtend_eq_of_mem A hzQ]
  have hv := fixed_stableAmplitude_error hR hD hc hp nativeStokesMultiplier A hfix ⟨z, hzQ⟩
  have hv' : ‖actualEntryAmplitude z - nativeStokesMultiplier‖ ≤
      2 * D * ‖A‖ / t + ‖A‖ ^ 2 / (4 * Real.sqrt t) := by
    simpa only [hval, hzn] using hv
  have hdlim : Tendsto (fun ε : ℝ => ‖deriv actualEntryAmplitude ((ε : ℂ) + z)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv actualEntryAmplitude z‖) :=
    hα.deriv.continuousAt.tendsto.norm.comp
      ((positive_horizontal_tendsto_punctured z).mono_right nhdsWithin_le_nhds)
  have hder : ‖deriv actualEntryAmplitude z‖ ≤
      4 * D * ‖A‖ / t + ‖A‖ ^ 2 / (2 * Real.sqrt t) := by
    apply le_of_tendsto hdlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hzB := selected_positive_shift_mem_bridgeDomain .lower ht hε
    have hzI := bridgeDomain_subset_interior .lower hR le_rfl hzB
    rw [actualEntryAmplitude_deriv_eq_stable hR A ha hh K heq hzB]
    have hd := stableAmplitude_deriv_bound hR hD hh hp nativeStokesMultiplier A ha hfix hzI
    have hnorm : t ≤ ‖(ε : ℂ) + z‖ := by
      rw [← hzn, add_comm]
      exact norm_le_horizontal_add hzQ.1 hε.le
    apply hd.trans
    gcongr
  simpa only [z, ray_negative_imaginary] using And.intro hv' hder

/-- Quantitative initial first jet, derived from the existing actual fixed
point. Both constants precede every real parameter t. -/
theorem actual_negative_ray_amplitude_jet :
    ∃ C T : ℝ, 0 < C ∧ 1 < T ∧ ∀ t : ℝ, T ≤ t →
      AnalyticAt ℂ actualEntryAmplitude (-(t : ℂ) * I) ∧
      ‖actualEntryAmplitude (-(t : ℂ) * I) - nativeStokesMultiplier‖ ≤ C / Real.sqrt t ∧
      ‖deriv actualEntryAmplitude (-(t : ℂ) * I)‖ ≤ C / Real.sqrt t := by
  obtain ⟨R, D, hR, hD, hh, hp, _, A, _, hfix, ha⟩ :=
    exists_actual_analytic_stableAmplitude .lower nativeStokesMultiplier
  obtain ⟨K, _, heq⟩ := actual_opposite_stable_real_tail hR hD hh hp A ha hfix
  let C := 4 * D * ‖A‖ + ‖A‖ ^ 2 + 1
  refine ⟨C, max R 2 + 1, by dsimp [C]; positivity, by linarith [le_max_right R 2], ?_⟩
  intro t ht
  have htR : R < t := by linarith [le_max_left R 2]
  have ht1 : 1 ≤ t := by linarith [le_max_right R 2]
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hs1 : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht1
  have hst : Real.sqrt t ≤ t := by nlinarith [Real.sq_sqrt ht0.le]
  have hb := actualEntryAmplitude_boundary_bounds hR hD hh hp A ha hfix K heq htR
  have hga := (stableNativeCandidate_analytic hR hh A ha).mono
    (bridgeDomain_subset_interior .lower hR le_rfl)
  have hupper := (actual_upper_lower_boundary_regular hR (stableNativeCandidate A) hga
    (stableNativeCandidate_continuousOn hR hh A) K heq htR).1
  have hzQ := selectedRay_mem_stableWedge .lower hR htR.le
  have hslit := stableWedge_slit hR hzQ
  have hα := ((Complex.differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hslit).mul
    analyticAt_id.cexp).mul (hupper.sub (hh _ hzQ))
  rw [ray_negative_imaginary] at hα
  refine ⟨hα, hb.1.trans ?_, hb.2.trans ?_⟩
  · calc
      _ ≤ 2 * D * ‖A‖ / Real.sqrt t + ‖A‖ ^ 2 / (4 * Real.sqrt t) := by gcongr
      _ ≤ C / Real.sqrt t := by
        dsimp [C]
        field_simp
        nlinarith [mul_nonneg hD (norm_nonneg A), sq_nonneg ‖A‖]
  · calc
      _ ≤ 4 * D * ‖A‖ / Real.sqrt t + ‖A‖ ^ 2 / (2 * Real.sqrt t) := by gcongr
      _ ≤ C / Real.sqrt t := by
        dsimp [C]
        field_simp
        nlinarith [sq_nonneg ‖A‖]

end WP.Analysis.PainleveActualEntry
