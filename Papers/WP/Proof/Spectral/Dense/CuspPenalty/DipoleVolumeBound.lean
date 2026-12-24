import Papers.WP.Proof.Spectral.Dense.CuspPenalty.RootedDipoleIntegral
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualOrderedCoefficients

/-! The physical one-complement sector is bounded by the original
truncated (R.5) coefficient factor. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open MeasureTheory Set
open scoped Classical BigOperators ENNReal

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The actual truncated one-complement expectation satisfies (R.6)
with the same ordered zero-boundary factor (R.5) and the length factor
(R.7). The tests exclude unstable components exactly as in (R.5). -/
theorem unordered_marked_dipole_truncation_upper
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    {g n h q r : ℕ} (hst : Stable g n) (hn : 1 ≤ n)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hr : 0 < r) (he : h+q+r = g+1) (θ L : ℝ) (hL : 0 ≤ L) :
    (∑ a ∈ Finset.range (n+1),
      if a ≤ ⌊θ*(complexity h r:ℝ)⌋₊ ∧ Stable h (r+a) ∧ Stable q (r+(n-a)) then
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
          ∫⁻ X, unorderedMarkedDipoleCount T (r:=r) h S L X ∂wpProbability G g n
      else 0) ≤
      ENNReal.ofReal ((Real.exp L*L^(2*r)/((2*r).factorial:ℝ)) *
        actualOrderedPenaltyZeroVolumeFactor P G g n h 0 0 1 (fun _ => r) (fun _ => q) θ) := by
  have hV : 0 < volumeModel P g n := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hst]
    exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hst hn
  have hM : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (volumeModel P g n) := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hst]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hst (by simp))).symm
  rw [actual_ordered_penalty_dipole_volume_eq P G g n h q r hst θ,Finset.mul_sum]
  have hnonneg (a : ℕ) : 0 ≤
      (n.choose a:ℝ)*volumeModel P h (r+a)*volumeModel P q (r+(n-a)) /
        volumeModel P g n / (r.factorial:ℝ) := by
    exact div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (volumeModel_nonneg_nonempty P h (r+a) (by omega)))
      (volumeModel_nonneg_nonempty P q (r+(n-a)) (by omega))) hV.le) (Nat.cast_nonneg _)
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_le_sum
    intro a _
    split_ifs with ha
    · have hs : Stable h (a+r) := by simpa only [add_comm] using ha.2.1
      have ht : Stable q (n-a+r) := by simpa only [add_comm] using ha.2.2
      refine (unordered_marked_dipole_sector_upper T RG MI hst h11 h20 hr he a hs ht L hL).trans_eq ?_
      have hF : 0 < (r.factorial:ℝ) := by positivity
      rw [hM, mul_assoc (ENNReal.ofReal (volumeModel P g n))⁻¹ (r.factorial:ℝ≥0∞)⁻¹,
        ←ENNReal.ofReal_inv_of_pos hV,
        ←ENNReal.ofReal_natCast r.factorial, ←ENNReal.ofReal_inv_of_pos hF,
        ←ENNReal.ofReal_mul (inv_nonneg.mpr hF.le),
        ←ENNReal.ofReal_mul (inv_nonneg.mpr hV.le),
        ←ENNReal.ofReal_natCast (n.choose a), ←ENNReal.ofReal_mul (Nat.cast_nonneg (n.choose a))]
      congr 1
      rw [add_comm r a,add_comm r (n-a)]
      ring
    · simp
  · intro a _
    apply mul_nonneg (by positivity)
    split_ifs
    · exact hnonneg a
    · exact le_rfl

end WP.V5.DenseGeometry
