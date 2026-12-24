import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootActualKestenSpine
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.NativeMoments
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.ZeroOffspringWeight

/-! The original black-spine mean suffices to normalize the actual area root
and its degree bias. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot RedSlots CutRootComparison

/-- Finiteness of the original offspring weight follows from its unit
size-weighted sum and its explicitly evaluated zero term. -/
theorem original_offspring_weight_tsum_ne_top :
    (∑' k : ℕ, rawOffspringWeight k) ≠ ∞ := by
  have htail : (∑' k : ℕ, (↑(k + 1) : ℝ≥0∞) * rawOffspringWeight (k + 1)) = 1 := by
    have h := original_ordinary_offspring_mean_one
    rw [tsum_eq_zero_add' ENNReal.summable] at h
    simpa using h
  have htailBound : (∑' k : ℕ, rawOffspringWeight (k + 1)) ≤ 1 := by
    rw [← htail]
    apply ENNReal.tsum_le_tsum
    intro k
    calc
      rawOffspringWeight (k + 1) = 1 * rawOffspringWeight (k + 1) := (one_mul _).symm
      _ ≤ (↑(k + 1) : ℝ≥0∞) * rawOffspringWeight (k + 1) := by
        gcongr
        norm_cast
        omega
  rw [tsum_eq_zero_add' ENNReal.summable, original_zero_offspring_weight]
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ne_top_of_le_ne_top (by simp) htailBound⟩

theorem actual_cutRoot_finite_from_black_spine : cutRootMeasure univ ≠ ∞ := by
  have h := cutRoot_degree_lintegral (fun _ => 1)
  simp only [lintegral_one, one_mul] at h
  rw [h]
  exact original_offspring_weight_tsum_ne_top

theorem actual_marked_black_degree_finite_from_black_spine : expectedChildren ≠ ∞ := by
  apply actual_marked_degree_moment_ne_top (fun K => K)
  rw [cutRoot_degree_lintegral]
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ENNReal.tsum_add,
    original_ordinary_offspring_mean_one]
  exact ENNReal.add_ne_top.mpr ⟨by simp, original_offspring_weight_tsum_ne_top⟩

end WP.V5.Brownian.BC.OrdinaryOffspring
