import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.NNReal.Basic

/-! The contraction estimate for an affine contour correction. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open scoped NNReal

/-- A bounded lower boundary operator and a bounded jump multiplication
produce a unique small-norm correction with the quantitative resolvent bound. -/
theorem existsUnique_contour_small_norm_correction {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    (lower jump : E → E) (w : E) {M K : ℝ≥0} (hSmall : M * K < 1)
    (hLowerSub : ∀ u v, lower (u - v) = lower u - lower v)
    (hJumpSub : ∀ u v, jump (u - v) = jump u - jump v)
    (hLower : ∀ v, ‖lower v‖ ≤ (M : ℝ) * ‖v‖) (hJump : ∀ v, ‖jump v‖ ≤ (K : ℝ) * ‖v‖) :
    ∃! u, u = lower (w + jump u) ∧ ‖u‖ ≤ (M : ℝ) * ‖w‖ / (1 - (M : ℝ) * (K : ℝ)) := by
  let T (u : E) := lower (w + jump u)
  have hT : ContractingWith (M * K) T := by
    refine ⟨hSmall, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    dsimp [T]
    rw [← hLowerSub, add_sub_add_left_eq_sub, ← hJumpSub]
    calc
      _ ≤ (M : ℝ) * ‖jump (u - v)‖ := hLower _
      _ ≤ (M : ℝ) * ((K : ℝ) * ‖u - v‖) := mul_le_mul_of_nonneg_left (hJump _) M.coe_nonneg
      _ = _ := by ring
  obtain ⟨u, hu, _, _⟩ := hT.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨u, ⟨hu.eq.symm, ?_⟩, fun v hv => ?_⟩
  · have hIneq : ‖u‖ ≤ (M : ℝ) * (‖w‖ + (K : ℝ) * ‖u‖) := calc
      _ = ‖T u‖ := congrArg norm hu.eq.symm
      _ ≤ (M : ℝ) * ‖w + jump u‖ := hLower _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add le_rfl (hJump _))) M.coe_nonneg
    have hPos : 0 < 1 - (M : ℝ) * (K : ℝ) := sub_pos.mpr (by exact_mod_cast hSmall)
    apply (le_div_iff₀ hPos).mpr
    nlinarith
  · exact (hT.eq_or_edist_eq_top_of_fixedPoints hv.1.symm hu).resolve_right (edist_ne_top _ _)

end WP.Analysis.PainleveCauchyActual
