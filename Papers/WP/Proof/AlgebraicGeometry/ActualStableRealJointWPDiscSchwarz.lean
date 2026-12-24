import Mathlib.Analysis.Complex.Schwarz

/-! The Schwarz equality case for a pointed conformal automorphism of the unit disc. -/

noncomputable section
set_option autoImplicit false

open Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Disc


def FixesCentre (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ Set.MapsTo f (ball 0 1) (ball 0 1) ∧ f 0 = 0

theorem rotation {f g : ℂ → ℂ} (hf : FixesCentre f) (hg : FixesCentre g)
    (he : Set.LeftInvOn g f (ball 0 1)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = z * c := by
  let w : ℂ := 2⁻¹
  have hw : w ∈ ball (0 : ℂ) 1 := by simp [w]; norm_num
  have hw' : w ≠ 0 := by norm_num [w]
  have hn : ‖f w‖ = ‖w‖ := by
    refine le_antisymm (Complex.norm_le_norm_of_mapsTo_ball hf.1
      (hf.2.1.mono_right ball_subset_closedBall) hf.2.2 (mem_ball_zero_iff.mp hw)) ?_
    have hh := Complex.norm_le_norm_of_mapsTo_ball hg.1
      (hg.2.1.mono_right ball_subset_closedBall) hg.2.2
      (mem_ball_zero_iff.mp (hf.2.1 hw))
    rwa [he hw] at hh
  have hh : ‖dslope f 0 w‖ = 1 / 1 := by
    rw [dslope_of_ne _ hw', slope_def_field, hf.2.2, sub_zero, sub_zero,
      norm_div, hn, div_self (norm_ne_zero_iff.mpr hw'), div_one]
  have hm : Set.MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    rw [hf.2.2]
    exact hf.2.1.mono_right ball_subset_closedBall
  have ha := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hf.1 hm hw hh
  refine ⟨_, hh.trans (div_one _), fun z hz => ?_⟩
  simpa only [hf.2.2, sub_zero, zero_add, smul_eq_mul] using ha hz

end Physical.Disc
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
