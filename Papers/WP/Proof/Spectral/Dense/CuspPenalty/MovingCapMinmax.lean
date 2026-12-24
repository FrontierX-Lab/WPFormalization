import Papers.WP.Proof.Spectral.Dense.CuspPenalty.MovingCapStar
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.FixedScoreCapMinmax
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps

/-! The physical collar trials for a moving band of non-nested planar caps. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.CoreSL
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.DenseCapCount WP.V5.DenseScales WP.V5.EndpointWaists WP.V5.DenseShifts
open scoped ENNReal UpperHalfPlane MatrixGroups
universe u v w z

/-- A fixed physical length cutoff that works simultaneously for the collar and cut estimates. -/
def movingCapCutoff : ℝ :=
  min (min (Real.pi / 6) ((2 * Real.exp 1)⁻¹) / 4) (min (1 / 2) (Real.arsinh 1))

theorem movingCapCutoff_pos : 0 < movingCapCutoff := by
  have ha : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr zero_lt_one
  exact lt_min (by positivity) (lt_min (by norm_num) ha)

theorem movingCapCutoff_lt_one : movingCapCutoff < 1 :=
  ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num : (1 : ℝ) / 2 < 1)

private theorem moving_cap_score (P : PsiTheory) {g n k : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hk : 2 ≤ k) {K L ell : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hlen : ell ≤ L) (hmass : K / 2 ≤ (k : ℝ) - 1) :
    capScore P g n k ell ≤ 2 * (L / K) * denseS P g n := by
  have hS := (dense_parameters_positive P g n hg hn).2.2.2.2
  apply (capScore_le_iff_length_le P hg hn hk _ _).mpr
  unfold capScoreRadius
  calc
    ell ≤ L := hlen
    _ = 2 * (L / K) * (K / 2) := by field_simp
    _ ≤ 2 * (L / K) * ((k : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = 2 * (L / K) * denseS P g n * ((k : ℝ) - 1) / denseS P g n := by field_simp

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}

/-- At least j+1 unnested selected caps give j positive spectral levels
at most L/K on the actual source surface. -/
theorem source_moving_caps_minmax
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hG : SourceGraphCertificates W) (C : CollarGeometry G H T)
    (K L : ℕ → ℝ) (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hK : 4 ≤ K g) (hL : 0 < L g) (hsmall : L g ≤ movingCapCutoff)
    (hs : Stable g n) (X : G.Moduli g n (fun _ => 0)) (j : ℕ)
    (hcard : j + 1 ≤ (movingCaps K L (H := H) X).card)
    (hpair : (movingNestedPairs K L (H := H) X).card = 0) :
    (j : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
      (hG g n hs X) {e | e.val ≤ L g / K g} := by
  let b := min (Real.pi / 6) ((2 * Real.exp 1)⁻¹)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hcut : L g ≤ b / 4 := hsmall.trans (min_le_left _ _)
  have hshort : L g < 2 * Real.arsinh 1 := by
    have ha : L g ≤ Real.arsinh 1 := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [hL, ha]
  obtain ⟨γ, o, root, U, ho, hroot, hstar⟩ :=
    moving_caps_actual_star T C K L hg hK hshort X hpair
  have hKpos : 0 < K g := lt_of_lt_of_le (by norm_num) hK
  have ht : 0 < L g / K g := div_pos hL hKpos
  have ht4 : L g / K g < 1 / 4 := by
    apply (div_lt_iff₀ hKpos).mpr
    linarith only [hK, hsmall.trans_lt movingCapCutoff_lt_one]
  have hRate : 2 * (L g / K g) * denseS P g n / denseS P g n ≤
      L g / K g * Real.pi ^ 2 / 2 := by
    have hS := (dense_parameters_positive P g n hg hn).2.2.2.2
    rw [mul_div_cancel_right₀ _ hS.ne', mul_comm 2, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.pi_gt_three]) ht.le
  have hnc := actual_source_cusp_not_compact W g n hs X (by omega)
  have hCount := actual_fixed_score_cap_minmax A T AC Cuts o X γ ho
    (sourceLift W g n hs X) hg hn root (by rw [hroot]; exact hg) U
    (fun i => (hstar i).2.1) (fun i => (hstar i).2.2.1)
    (fun i => (hstar i).2.2.2.1) (fun i => (hstar i).2.2.2.2.2)
    (2 * (L g / K g) * denseS P g n) b (L g) (L g / K g) hb
    (min_le_right _ _) (min_le_left _ _) hcut ht ht4 (fun i => (hstar i).1)
    (fun i => moving_cap_score P hg hn (H.planar_stable _ _ (hstar i).2.2.2.1)
      hKpos hL (hstar i).1 (hstar i).2.2.2.2.1)
    hRate (hG g n hs X) hnc
  have hj : j ≤ (movingCaps K L (H := H) X).card - 1 := by omega
  exact le_trans (by exact_mod_cast hj) hCount

end WP.V5.DenseGeometry
