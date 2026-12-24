import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.RawReindex
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.CellVolume
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualRedIncomingPartitionDerivative

/-! The total mass of the biased red-incoming angular cells. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common P0RootProposal MeasureTheory Set VertexRoot CyclicReroot WP.Analysis
open scoped ENNReal

theorem authorCell_volume (s : Shape) :
    authorCell s univ = patchAngularVolume (redIncomingPatch s) := by
  exact (Measure.map_apply (μ := patchCellMeasure (redPatch s))
    (WP.V5.BC.measurable_sigma_inclusion (redPatch s)) MeasurableSet.univ).trans rfl

theorem authorRootRaw_degree_sum :
    authorRootRaw univ =
      ∑' k : ℕ, ((k : ℝ≥0∞) * ENNReal.ofReal (ordinaryQ ^ k)) * redIncomingCoefficient k := by
  rw [authorRootRaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [redIncomingCoefficient, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro s
  rw [tsum_eq_single s.numLeaves]
  · simp only [Measure.smul_apply, smul_eq_mul, authorCell_volume, ↓reduceIte]
  · intro k hk
    simp [Ne.symm hk]

private theorem degree_term (k : ℕ) :
    ((k : ℝ≥0∞) * ENNReal.ofReal (ordinaryQ ^ k)) * redIncomingCoefficient k =
      ENNReal.ofReal (ordinaryQ * ((k : ℝ) * (ordinaryQ / 4) ^ (k - 1) *
        (treeCoefficient k 0).toReal)) := by
  have htree : treeCoefficient k 0 ≠ ∞ := by
    rw [← Common.legacy_treeCoefficient]
    exact (WP.V5.BC.treeCoefficient_lt_top 0 k).ne
  have hq := ordinaryQ_pos
  rw [redIncomingCoefficient_eq]
  cases k with
  | zero => simp
  | succ n =>
    have he : ordinaryQ * (((n + 1 : ℕ) : ℝ) * (ordinaryQ / 4) ^ (n + 1 - 1) *
        (treeCoefficient (n + 1) 0).toReal) =
        ((n + 1 : ℕ) : ℝ) * ordinaryQ ^ (n + 1) *
          ((1 / 4 : ℝ) ^ n * (treeCoefficient (n + 1) 0).toReal) := by
      rw [Nat.add_sub_cancel, pow_succ, div_pow, div_pow]
      simp only [one_pow]
      ring
    rw [he, Nat.add_sub_cancel, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal htree,
      ENNReal.ofReal_pow (by positivity : 0 ≤ (1 / 4 : ℝ)),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num

theorem authorRootRaw_mass :
    authorRootRaw univ = ENNReal.ofReal (ordinaryQ / H (Real.pi / 2)) := by
  have hHalf : H (Real.pi / 2) = J0 (WP.firstJ₀Zero / 2) := by
    unfold H
    congr 1
    field_simp
  have hq := ordinaryQ_pos
  rw [authorRootRaw_degree_sum, hHalf, div_eq_mul_inv,
    ← CoefficientRoot.actualRedIncoming_partition_derivative, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (CoefficientRoot.actualRedIncoming_partition_derivative_summable.mul_left _)]
  exact tsum_congr degree_term

theorem authorRootRaw_pos : 0 < authorRootRaw univ := by
  rw [authorRootRaw_mass]
  apply ENNReal.ofReal_pos.mpr
  refine div_pos ordinaryQ_pos ?_
  rw [← Common.legacy_H]
  exact WP.V5.BC.criticalH_pos _ ⟨by positivity, by linarith [Real.pi_pos]⟩

theorem authorRootRaw_lt_top : authorRootRaw univ < ∞ := by
  rw [authorRootRaw_mass]
  exact ENNReal.ofReal_lt_top

end WP.V5.Brownian.BC.P0AuthorRebase
