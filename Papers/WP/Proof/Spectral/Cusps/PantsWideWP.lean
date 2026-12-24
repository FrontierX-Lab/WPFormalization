import Papers.WP.Proof.Spectral.Cusps.PantsWidePositive
import Papers.WP.Proof.Spectral.Cusps.ActualResidualPantsSourceCount
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

/-! The two pants tests for the actual source low spectrum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.ShortPantsResidual

open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.ShortCurves WP.V5.Stage1.CriticalMatching
open scoped ENNReal

universe u v w z

private theorem pants_wide_collar : (1 / 24 : ℝ) < 2 * Real.arsinh 1 := by
  have hS : (1 : ℝ) ≤ Real.sqrt (1 + 1 ^ 2) := Real.le_sqrt_of_sq_le (by norm_num)
  have hA : Real.log 2 ≤ Real.arsinh 1 := by
    unfold Real.arsinh
    exact Real.log_le_log (by norm_num) (by linarith)
  linarith [Real.log_two_gt_d9]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    (T : MulticurveTopology.{u, v, w, z} G H)
    (RG : MulticurveRestrictionGeometry G H T) (C : CollarGeometry G H T)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)
    (hG : SourceGraphCertificates W)

include RG C Cuts in
theorem source_many_pants_low_count (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (ε : ℝ)
    (hg : 1 ≤ g) (hp : 0 < ε) (hq : ε < 1 / 4) (hc : j + 1 ≤ H.pantsCount X (ε / 6)) :
    (j : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
      (hG g n hs X) {e | e.val ≤ ε} := by
  rw [← original_planar_pants_count_eq_positive_genus T hg X _] at hc
  let l := sourceLift W g n hs X
  obtain ⟨F, hS, hD, z, hz, hLen, hType, hDis⟩ :=
    original_short_pants_actual_cut_family T RG C AC Cuts X l (ε / 6)
      (lt_trans (by linarith) pants_wide_collar)
  have he : 6 * (ε / 6) = ε := by ring
  have h := pants_wide_positive_count l.group (measure_ne_top _ _) F hS hD
    (by omega : 0 < planarCuspCount T X 2 (ε / 6)) z hz (ε / 6) (by positivity)
    (he.trans_lt hq) hLen hType hDis (hG g n hs X)
  rw [he] at h
  exact (Nat.cast_le.mpr (by omega : j ≤ planarCuspCount T X 2 (ε / 6) - 1)).trans h

include RG C Cuts in
theorem source_single_pant_low_count :
    ∃ c : ℝ, 0 < c ∧ ∀ (g n : ℕ) (hs : WP.Stable g n), 2 ≤ g →
      ∀ (X : G.Moduli g n (fun _ => 0)) (L : ℝ), 0 < L → L ≤ 1 → c * L < 1 / 4 →
      1 ≤ H.pantsCount X L → (1 : ℝ≥0∞) ≤
      ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
        (hG g n hs X) {e | e.val ≤ c * L} := by
  refine ⟨96, by norm_num, ?_⟩
  intro g n hs hg X L hp _ hq hc
  rw [← original_planar_pants_count_eq_positive_genus T (by omega) X _] at hc
  let l := sourceLift W g n hs X
  obtain ⟨F, hS, hD, z, hz, hLen, hType, _⟩ :=
    original_short_pants_actual_cut_family T RG C AC Cuts X l L
      (lt_trans (by linarith) pants_wide_collar)
  let i : Fin (planarCuspCount T X 2 L) := ⟨0, hc⟩
  have harea : OrbitSurface.area l.group univ =
      ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))) :=
    (Joint.lift_area_univ (literalFamily W hG g n hs) X).trans (B.actualArea g n hs X)
  have ha : 4 * Real.pi ≤ (OrbitSurface.area l.group).real univ := by
    have hg' : 2 ≤ (g : ℝ) := by exact_mod_cast hg
    have hge : 2 ≤ 2 * (g : ℝ) - 2 + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [measureReal_def, harea, ENNReal.toReal_ofReal (by positivity)]
    nlinarith [Real.pi_pos]
  exact pants_single_positive_count l.group (measure_ne_top _ _) F hS hD (z i) (hz i)
    L hp hq hLen (hType i) ha (hG g n hs X)

end WP.V5.Spectral.ShortPantsResidual
