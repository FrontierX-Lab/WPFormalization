import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelGerm
import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelSigns

noncomputable section
namespace WP.Analysis.PainleveBorel
open scoped NNReal

lemma coefficient_norm_not_summable :
    ¬Summable (fun n : ℕ => ‖(coefficient n:ℂ)‖) := by
  intro hs
  have hsub := hs.comp_injective (show Function.Injective (fun m : ℕ => 2*m+3) by
    intro a b he; dsimp at he; omega)
  have hminor : Summable (fun m : ℕ => (196/1875:ℝ)/(m+1)) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hsub
    change (196/1875:ℝ)/(m+1) ≤ ‖(coefficient (2*m+3):ℂ)‖
    rw [Complex.norm_ratCast, abs_of_nonpos (by exact_mod_cast coefficient_nonpos (2*m+3))]
    have hc : (((196/1875:ℚ)/(m+1):ℚ):ℝ) ≤ ((-coefficient (2*m+3):ℚ):ℝ) :=
      Rat.cast_le.mpr (coefficient_odd_lower m)
    push_cast at hc
    simpa only [Rat.cast_neg] using hc
  have hinv : Summable (fun m : ℕ => 1/((m:ℝ)+1)) := by
    convert hminor.mul_left (1875/196:ℝ) using 1
    funext m
    ring
  apply Real.not_summable_one_div_natCast
  exact (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hinv)

/-- The canonical native Borel series has exactly the first-singularity radius.
This does not assert slit continuation or the singularity's square-root form. -/
theorem borelSeries_radius_eq_one : borelSeries.radius = 1 := by
  apply le_antisymm _ borelSeries_radius_lower
  apply le_of_not_gt
  intro hr
  have hs := borelSeries.summable_norm_mul_pow (r := (1:ℝ≥0)) (by simpa using hr)
  apply coefficient_norm_not_summable
  simpa [borelSeries, FormalMultilinearSeries.ofScalars_norm] using hs

end WP.Analysis.PainleveBorel
