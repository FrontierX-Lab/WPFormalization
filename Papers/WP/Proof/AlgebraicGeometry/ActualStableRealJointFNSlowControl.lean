import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNSlowWidth

/-! Bounded differential of the height in the full product Poincaré frame. -/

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

theorem diagonal_sum (b : Fin d → Bool) (z v : Model d) :
    diagonal b z v =
      ∑ j, axis j ((if b j then width (z j) else 1) • v j) := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i,axis_eq]
  · rfl
  · intro j _ hji
    exact axis_ne (Ne.symm hji) _
  · simp

theorem slow_control {s : Finset (Fin d)} {f : Model d → ℝ}
    (hr : LocallySmooth f) (hl : ∀ᶠ z in 𝓝 (0 : Model d), product s z ≤ f z)
    (hv : ∀ᶠ z in 𝓝 (0 : Model d), ∀ j ∈ s, z j = 0 → f z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝 (0 : Model d), z ∈ poly (mask s) → 0 < f z →
      ‖(fderiv ℝ (slow ∘ f) z).comp (diagonal (mask s) z)‖ ≤ B := by
  have h := double_of_nonneg (hl.mono fun _ hx => (Crossing.nonneg _ _).trans hx) hv
  obtain ⟨A,hA,h'⟩ := h.bound hr
  have hu : ∀ᶠ z in 𝓝 (0 : Model d), f z ≤ (A + 1) * product s z :=
    h'.mono fun _ hz => (le_abs_self _).trans (hz.trans
      (mul_le_mul_of_nonneg_right (lt_add_one _).le (Crossing.nonneg _ _)))
  choose C hC h₁ using derivative_slot hr h (by positivity : 0 < A+1) hu
  refine ⟨∑ j, C j,Finset.sum_nonneg fun j _ => hC j,?_⟩
  filter_upwards [hr,hl,eventually_all.mpr h₁] with z hf hz hz' hp ht
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ => hC j)
  intro x
  rw [ContinuousLinearMap.comp_apply,diagonal_sum,map_sum,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  let w := (if mask s j then width (z j) else 1) • x j
  have hd := (slow_smooth ht).differentiableAt (by simp)
  have he : fderiv ℝ (slow ∘ f) z (axis j w) = deriv slow (f z) * part j f z w := by
    rw [fderiv_comp z hd (hf.differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
    rw [hd.hasDerivAt.hasFDerivAt.fderiv,mul_comm]
    rfl
  rw [he,norm_mul]
  apply (mul_le_mul_of_nonneg_left ((part j f z).le_opNorm w) (norm_nonneg _)).trans
  rw [show ‖w‖ = |if mask s j then width (z j) else 1| * ‖x j‖ from norm_smul _ _,
    ← mul_assoc,← mul_assoc]
  exact mul_le_mul (hz' j hp ht hz) (norm_le_pi_norm x j) (norm_nonneg _) (hC j)

end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
