import Papers.WP.Proof.Local.GenuineCutModuli.ActualOneHoledBoundaryMoment
import Mathlib.MeasureTheory.Constructions.Pi

/-! The weighted integral in the unique positive length coordinate of
the original one-holed torus cut. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.GenuineChildCut.OneBoundary

/-- Evaluation at the single retained edge preserves the restricted
coordinate integral, with positive physical length on both sides. -/
theorem original_one_edge_positive_coordinate_lintegral (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in {x : Fin 1 → ℝ | ∀ j, 0 < x j}, f (x 0)) =
      ∫⁻ t in Ioi (0 : ℝ), f t := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hE : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hSet : {x : Fin 1 → ℝ | ∀ j, 0 < x j} = e ⁻¹' Ioi (0 : ℝ) := by
    ext x
    constructor
    · exact fun h => h 0
    · intro h j
      rw [Subsingleton.elim j 0]
      exact h
  rw [hSet]
  exact hE.setLIntegral_comp_preimage_emb e.measurableEmbedding f _

/-- The genuine positive seam length and its twist-period factor give
the exact normalized half-gap integral for the one-holed torus. -/
theorem original_one_holed_positive_coordinate_moment (L : ℝ) (hL : 0 ≤ L) :
    (∫⁻ x in {x : Fin 1 → ℝ | ∀ j, 0 < x j},
      ENNReal.ofReal (originalOneHoledHalfGap L (x 0)) *
        ∏ j : Fin 1, ENNReal.ofReal (x j)).toReal = Real.pi ^ 2 / 12 + L ^ 2 / 48 := by
  calc
    _ = (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (originalOneHoledHalfGap L t) * ENNReal.ofReal t).toReal := by
      simpa only [Fin.prod_univ_one] using congrArg ENNReal.toReal
        (original_one_edge_positive_coordinate_lintegral
          (fun t : ℝ => ENNReal.ofReal (originalOneHoledHalfGap L t) * ENNReal.ofReal t))
    _ = _ := original_one_holed_halfGap_length_moment L hL

end WP.V5.GenuineChildCut.OneBoundary
