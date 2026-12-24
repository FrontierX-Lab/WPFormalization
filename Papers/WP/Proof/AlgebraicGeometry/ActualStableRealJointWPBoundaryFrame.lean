import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryWidth

/-! The extra logarithm controls the inverse diagonal frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

variable {d : ℕ}
local notation "E" => RealModel d

open ComplexEtale.Crossing

open Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d

def rate (b : Bool) (z v : ℂ) := ‖v‖ / wide (displaced b z)

def cost (s : Finset (Fin d)) (z v : Model d) :=
  ∑ j, (rate (mask s j) (z j) (v j)) ^ 2

theorem inverse_diagonal {s : Finset (Fin d)} {z : Model d} (h : z ∈ poly (mask s))
    {t B : ℝ} (ht : 0 < t) (hB : 0 < B) (hb : t ≤ B * product s z)
    {K : ℝ} (hk : 0 < K)
    (hk' : ∀ j, displaced false (z j) ∈ disk ∧ wide (displaced false (z j)) ≤ K)
    (v : Model d) :
    ∃ w : Model d, diagonal (mask s) z w = v ∧
      ‖w‖ ≤ (1 + |Real.log B| + K) * slower t * Real.sqrt (cost s z v) := by
  let b := mask s
  let a (j : Fin d) := if b j then width (z j) else 1
  have hp (j) : 0 < a j := by
    unfold a
    split
    next he => exact width_pos ((h j).1 he)
    exact one_pos
  let w : Model d := fun j => (a j)⁻¹ • v j
  refine ⟨w,?_,?_⟩
  · funext j
    change a j • (a j)⁻¹ • v j = v j
    rw [smul_smul,mul_inv_cancel₀ (hp j).ne',one_smul]
  let M := 1 + |Real.log B| + K
  have hm : 0 < M := by unfold M; positivity
  have hw (j) : 0 < wide (displaced (b j) (z j)) ∧
      wide (displaced (b j) (z j)) ≤ M * slower t * a j := by
    by_cases hj : b j = true
    · have hz := (h j).1 hj
      rw [show displaced (b j) (z j) = z j by simp [displaced,hj],
        show a j = width (z j) by simp [a,hj]]
      exact ⟨wide_pos hz,(wide_bound h ht hB hb ((selected _).mp hj)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right hk.le) (slower_pos t).le) (width_pos hz).le)⟩
    have he : b j = false := Bool.eq_false_iff.mpr hj
    rw [he,show a j = 1 by simp [a,hj],mul_one]
    refine ⟨wide_pos (hk' j).1,(hk' j).2.trans ?_⟩
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ 1 + |Real.log B|)).trans
      (le_mul_of_one_le_right hm.le (slower_ge t))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hm.le (slower_pos t).le)
    (Real.sqrt_nonneg _))).mpr
  intro j
  have hx : rate (b j) (z j) (v j) ≤ Real.sqrt (cost s z v) := by
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun k => rate (b k) (z k) (v k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have he := mul_le_mul_of_nonneg_left hx (mul_pos hm (slower_pos t)).le
  apply le_trans _ he
  unfold rate w
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp j)).le,← div_eq_inv_mul,
    ← mul_div_assoc,div_le_div_iff₀ (hp j) (hw j).1]
  exact (mul_le_mul_of_nonneg_left (hw j).2 (norm_nonneg _)).trans (le_of_eq (by ring))

end Poincare
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
