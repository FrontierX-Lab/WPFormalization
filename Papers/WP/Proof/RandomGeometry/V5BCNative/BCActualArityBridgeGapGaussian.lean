import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeWienerCandidate
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! An actual Gaussian coordinate separating two compact time intervals of the Wiener bridge. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W : Measure WienerPath := standardWienerPathLaw.toMeasure
private abbrev A := actualBCMarkedProjectionVariance (1, 0)
private def t₁ : ArityTime := ⟨1, zero_le_one, le_rfl⟩
private def X (t : ArityTime) (B : WienerPath) := actualMarkedBridgeCenteredWiener B t

private theorem memLp_eval (t : ArityTime) : MemLp (X t) 2 W :=
  (actualMarkedBridgeCenteredWiener_isGaussianProcess.hasGaussianLaw_eval t).memLp_two

private theorem eval_covariance (s t : ArityTime) :
    cov[X s, X t; W] = A * (min (s : ℝ) (t : ℝ) - (s : ℝ) * (t : ℝ)) := by
  change cov[fun B => actualMarkedBridgeCenteredWiener B s,
    fun B => actualMarkedBridgeCenteredWiener B t; W] = _
  simpa only [actualMarkedBridgeWiener, ContinuousMap.coe_mk, mul_zero, add_zero] using
    actualMarkedBridgeWiener_covariance 0 s t

/-- A Gaussian coordinate changes the height on the second interval by a single constant,
and has zero covariance throughout the first interval. -/
def actualArityBridgeGapCoordinate (b c d : ArityTime) (B : WienerPath) : ℝ :=
  (X c B - X b B) / ((c : ℝ) - b) + (X d B - X t₁ B) / (1 - (d : ℝ))

private theorem memLp_increment_div (s t : ArityTime) (a : ℝ) :
    MemLp (fun B => (X s B - X t B) / a) 2 W := by
  simpa only [div_eq_inv_mul, Pi.sub_apply] using
    (((memLp_eval s).sub (memLp_eval t)).const_mul a⁻¹)

private theorem gap_memLp (b c d : ArityTime) :
    MemLp (actualArityBridgeGapCoordinate b c d) 2 W := by
  unfold actualArityBridgeGapCoordinate
  exact (memLp_increment_div c b _).add (memLp_increment_div d t₁ _)

theorem actualArityBridgeGapCoordinate_hasGaussianLaw (b c d : ArityTime) :
    HasGaussianLaw (actualArityBridgeGapCoordinate b c d) W := by
  classical
  let S : Finset ArityTime := {b, c, d, t₁}
  let proj (t : ArityTime) (ht : t ∈ S) : (S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨t, ht⟩
  let L := (((c : ℝ) - b)⁻¹) • (proj c (by simp [S]) - proj b (by simp [S])) +
    ((1 - (d : ℝ))⁻¹) • (proj d (by simp [S]) - proj t₁ (by simp [S]))
  convert (actualMarkedBridgeCenteredWiener_isGaussianProcess.hasGaussianLaw S).map L using 1
  funext B
  simp [L, proj, actualArityBridgeGapCoordinate, X, div_eq_inv_mul]

private theorem cov_gap (b c d t : ArityTime) :
    cov[X t, actualArityBridgeGapCoordinate b c d; W] =
    A * ((min (t : ℝ) (c : ℝ) - min (t : ℝ) (b : ℝ) -
      (t : ℝ) * ((c : ℝ) - b)) / ((c : ℝ) - b) +
      (min (t : ℝ) (d : ℝ) - (t : ℝ) -
        (t : ℝ) * ((d : ℝ) - 1)) / (1 - (d : ℝ))) := by
  unfold actualArityBridgeGapCoordinate
  rw [show (fun B : WienerPath =>
      (X c B - X b B) / ((c : ℝ) - b) + (X d B - X t₁ B) / (1 - (d : ℝ))) =
        (fun B => (X c B - X b B) / ((c : ℝ) - b)) +
        (fun B => (X d B - X t₁ B) / (1 - (d : ℝ))) from rfl,
    covariance_add_right (memLp_eval t)
      (memLp_increment_div c b _) (memLp_increment_div d t₁ _),
    covariance_fun_div_right, covariance_fun_div_right,
    covariance_fun_sub_right (memLp_eval t) (memLp_eval c) (memLp_eval b),
    covariance_fun_sub_right (memLp_eval t) (memLp_eval d) (memLp_eval t₁)]
  simp only [eval_covariance, t₁, min_eq_left t.2.2]
  ring

theorem actualArityBridgeGapCoordinate_cov_left {b c d t : ArityTime}
    (hbc : b < c) (hcd : c ≤ d) (hd : (d : ℝ) < 1) (ht : t ≤ b) :
    cov[fun B => actualMarkedBridgeCenteredWiener B t, actualArityBridgeGapCoordinate b c d; W] =
      0 := by
  change cov[X t, actualArityBridgeGapCoordinate b c d; W] = 0
  have hgap : 0 < (c : ℝ) - b := sub_pos.mpr hbc
  have htail : 0 < 1 - (d : ℝ) := sub_pos.mpr hd
  rw [cov_gap, min_eq_left (show (t : ℝ) ≤ (c : ℝ) from ht.trans hbc.le),
    min_eq_left (show (t : ℝ) ≤ (b : ℝ) from ht),
    min_eq_left (show (t : ℝ) ≤ (d : ℝ) from ht.trans (hbc.le.trans hcd))]
  field_simp [hgap.ne', htail.ne']
  ring

theorem actualArityBridgeGapCoordinate_cov_right {b c d t : ArityTime}
    (hbc : b < c) (hd : (d : ℝ) < 1) (htc : c ≤ t) (htd : t ≤ d) :
    cov[fun B => actualMarkedBridgeCenteredWiener B t, actualArityBridgeGapCoordinate b c d; W] =
      A := by
  change cov[X t, actualArityBridgeGapCoordinate b c d; W] = A
  have hgap : 0 < (c : ℝ) - b := sub_pos.mpr hbc
  have htail : 0 < 1 - (d : ℝ) := sub_pos.mpr hd
  rw [cov_gap, min_eq_right (show (c : ℝ) ≤ (t : ℝ) from htc),
    min_eq_right (show (b : ℝ) ≤ (t : ℝ) from hbc.le.trans htc),
    min_eq_left (show (t : ℝ) ≤ (d : ℝ) from htd)]
  field_simp [hgap.ne', htail.ne']
  ring

private theorem gap_cov_one (b c d : ArityTime) :
    cov[X t₁, actualArityBridgeGapCoordinate b c d; W] = 0 := by
  rw [cov_gap]
  simp [t₁, min_eq_right c.2.2, min_eq_right b.2.2, min_eq_right d.2.2]

/-- The separating coordinate is nondegenerate for two separated interior intervals. -/
theorem actualArityBridgeGapCoordinate_variance {b c d : ArityTime}
    (hbc : b < c) (hcd : c ≤ d) (hd : (d : ℝ) < 1) :
    Var[actualArityBridgeGapCoordinate b c d; W] =
      A / ((c : ℝ) - b) + A / (1 - (d : ℝ)) := by
  let S := actualArityBridgeGapCoordinate b c d
  rw [← covariance_self (gap_memLp b c d).aemeasurable]
  change cov[S, S; W] = _
  conv_lhs =>
    arg 1
    unfold S actualArityBridgeGapCoordinate
    change (fun B => (X c B - X b B) / ((c : ℝ) - b)) +
      (fun B => (X d B - X t₁ B) / (1 - (d : ℝ)))
  rw [covariance_add_left
      (memLp_increment_div c b _) (memLp_increment_div d t₁ _)
      (gap_memLp b c d),
    covariance_fun_div_left, covariance_fun_div_left,
    covariance_fun_sub_left (memLp_eval c) (memLp_eval b) (gap_memLp b c d),
    covariance_fun_sub_left (memLp_eval d) (memLp_eval t₁) (gap_memLp b c d)]
  have hb : cov[X b, S; W] = 0 :=
    actualArityBridgeGapCoordinate_cov_left hbc hcd hd le_rfl
  have hc : cov[X c, S; W] = A :=
    actualArityBridgeGapCoordinate_cov_right hbc hd le_rfl hcd
  have hD : cov[X d, S; W] = A :=
    actualArityBridgeGapCoordinate_cov_right hbc hd hcd le_rfl
  change (cov[X c, S; W] - cov[X b, S; W]) / ((c : ℝ) - b) +
    (cov[X d, S; W] - cov[X t₁, S; W]) / (1 - (d : ℝ)) = _
  rw [hb, hc, hD, show cov[X t₁, S; W] = 0 from gap_cov_one b c d]
  simp

end WP.V5.Brownian.BC.OrdinaryOffspring
