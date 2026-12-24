import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper
import Papers.WP.Proof.Volumes.ClosedVolumePositivity
import Papers.WP.Proof.Critical.CutBoundaryEnvelope

/-! The original cusp and handle factors evaluated on the actual numerical
intersection family, including the genus shift at zero marked points. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External

lemma volumeModel_eq_W_at_zero (P : PsiTheory) (g p : ℕ) :
    volumeModel P g p = (4 : ℝ)^(dimension g p) * W P g p 0 / (4 : ℝ)^g := by
  have hv := mixedBracket_eq_scaled_normalized_zero P g (List.replicate p 0)
  simp only [List.length_replicate] at hv
  rw [volumeModel, hv, W]
  field_simp

lemma cuspCorrection_eq_cuspVolume_ratio {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (g p : ℕ) (hg : 2 ≤ g) :
    cuspCorrection P g p 0 =
      (4 * Real.pi^2 * (complexity g p : ℝ)) * cuspVolume G g p / cuspVolume G g (p + 1) := by
  have hs (k : ℕ) : Stable g k := by unfold Stable; omega
  rw [Geometry.cuspVolume_eq_volumeModel P G g p (hs p),
    Geometry.cuspVolume_eq_volumeModel P G g (p + 1) (hs (p + 1)),
    volumeModel_eq_W_at_zero, volumeModel_eq_W_at_zero, cuspCorrection, A_zero_parameter]
  have hd : dimension g (p + 1) = dimension g p + 1 := by unfold dimension; omega
  rw [hd, pow_succ]
  have hW : 0 < W P g (p + 1) 0 := W_pos P g (p + 1) (by omega) (hs _)
    0 ⟨le_rfl, y₀_pos.le⟩
  field_simp [hW.ne', Real.pi_ne_zero]
  ring

lemma genusCorrection_eq_cuspVolume_ratio {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (g p : ℕ) (hg : 2 ≤ g) :
    genusCorrection P g p 0 = cuspVolume G (g - 1) (p + 2) / cuspVolume G g p := by
  have hs : Stable g p := by unfold Stable; omega
  have hs' : Stable (g - 1) (p + 2) := by unfold Stable; omega
  rw [Geometry.cuspVolume_eq_volumeModel P G g p hs,
    Geometry.cuspVolume_eq_volumeModel P G (g - 1) (p + 2) hs',
    volumeModel_eq_W_at_zero, volumeModel_eq_W_at_zero, genusCorrection_of_pos P g p 0 (by omega)]
  have hd : dimension g p = dimension (g - 1) (p + 2) + 1 := by unfold dimension; omega
  have hgenus : g = (g - 1) + 1 := by omega
  have h4 : (4 : ℝ)^g = (4 : ℝ)^(g - 1) * 4 := by conv_lhs => rw [hgenus, pow_succ]
  rw [hd, pow_succ, h4]
  have hFactor : (4 : ℝ)^(dimension (g - 1) (p + 2)) / (4 : ℝ)^(g - 1) ≠ 0 := by positivity
  have h1 : (4 : ℝ)^(dimension (g - 1) (p + 2)) * W P (g - 1) (p + 2) 0 / (4 : ℝ)^(g - 1) =
      ((4 : ℝ)^(dimension (g - 1) (p + 2)) / (4 : ℝ)^(g - 1)) * W P (g - 1) (p + 2) 0 := by ring
  have h2 : (4 : ℝ)^(dimension (g - 1) (p + 2)) * 4 * W P g p 0 /
      ((4 : ℝ)^(g - 1) * 4) =
      ((4 : ℝ)^(dimension (g - 1) (p + 2)) / (4 : ℝ)^(g - 1)) * W P g p 0 := by
    field_simp
  rw [h1, h2, mul_div_mul_left _ _ hFactor]

/-- The closed handle ratio uses the very same one-marked handle estimate
and the two original cusp estimators. Their complexity factors agree. -/
theorem genusCorrection_zero_markings_closed_identity {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 3 ≤ g) :
    genusCorrection P g 0 0 =
      genusCorrection P g 1 0 * cuspCorrection P (g - 1) 2 0 / cuspCorrection P g 0 0 := by
  rw [genusCorrection_eq_cuspVolume_ratio G g 0 (by omega),
    genusCorrection_eq_cuspVolume_ratio G g 1 (by omega),
    cuspCorrection_eq_cuspVolume_ratio G (g - 1) 2 (by omega),
    cuspCorrection_eq_cuspVolume_ratio G g 0 (by omega)]
  have hcomp : complexity (g - 1) 2 = complexity g 0 := by unfold complexity; omega
  rw [hcomp]
  have hs (p : ℕ) : Stable g p := by unfold Stable; omega
  have hs' (p : ℕ) : Stable (g - 1) p := by unfold Stable; omega
  have hPos1 : 0 < cuspVolume G g 1 := by
    rw [Geometry.cuspVolume_eq_volumeModel P G _ _ (hs _)]
    exact Critical.cut_volumeModel_pos P g 1 (by omega) (hs _)
  have hPos0 : 0 < cuspVolume G g 0 := by
    rw [Geometry.cuspVolume_eq_volumeModel P G _ _ (hs _)]
    exact WP.V5.Stage1.ShortTight.volumeModel_closed_pos P g (by omega)
  have hPos3 : 0 < cuspVolume G (g - 1) 3 := by
    rw [Geometry.cuspVolume_eq_volumeModel P G _ _ (hs' _)]
    exact Critical.cut_volumeModel_pos P (g - 1) 3 (by omega) (hs' _)
  have hC : 0 < (complexity g 0 : ℝ) := by
    exact_mod_cast (show 0 < complexity g 0 by unfold complexity; omega)
  simp only [Nat.reduceAdd]
  field_simp [hPos0.ne', hPos1.ne', hPos3.ne', hC.ne', Real.pi_ne_zero]

end WP.V5.Spectral.LeadingPantsVolumeProof
