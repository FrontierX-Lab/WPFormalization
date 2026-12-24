import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFrameCut
/-! Telescoping the homogeneous terms of two evaluations in one fixed direction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Finset
open scoped NNReal ENNReal Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (p : FormalMultilinearSeries ℂ E ℂ) (v : E)

def branch (i : Fin (n + 1)) (j : Fin n) : E × E →L[ℂ] E :=
  if i.succAbove j < i then ContinuousLinearMap.fst ℂ E E else ContinuousLinearMap.snd ℂ E E

def term (i : Fin (n + 1)) : (E × E) [×n]→L[ℂ] ℂ :=
  ((p (n + 1)).curryMid i v).compContinuousLinearMap (branch i)

def quotient : FormalMultilinearSeries ℂ (E × E) ℂ :=
  fun m => ∑ i : Fin (m + 1), term p v i

theorem branch_bound (i : Fin (n + 1)) (j : Fin n) : ‖branch (E := E) i j‖ ≤ 1 := by
  unfold branch
  split
  · exact ContinuousLinearMap.norm_fst_le _ _ _
  exact ContinuousLinearMap.norm_snd_le _ _ _

theorem term_bound (i : Fin (n + 1)) :
    ‖term p v i‖ ≤ ‖p (n + 1)‖ * ‖v‖ := by
  apply (((p (n + 1)).curryMid i v).norm_compContinuousLinearMap_le (branch i)).trans
  have h : ∏ j, ‖branch (E := E) i j‖ ≤ 1 :=
    by
      simpa using (Finset.prod_le_prod₀ (s := univ) (f := fun j => ‖branch (E := E) i j‖)
        (g := fun _ => (1 : ℝ)) (fun _ _ => norm_nonneg _) (fun j _ => branch_bound i j))
  apply (mul_le_of_le_one_right (norm_nonneg _) h).trans
  simpa only [ContinuousMultilinearMap.norm_curryMid] using
    ((p (n + 1)).curryMid i).le_opNorm v

theorem bound (m : ℕ) :
    ‖quotient p v m‖ ≤ ((m : ℝ) + 1) * (‖p (m + 1)‖ * ‖v‖) := by
  unfold quotient
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => term_bound p v i).trans ?_)
  simp [nsmul_eq_mul]

theorem radius (h : 0 < p.radius) : 0 < (quotient p v).radius := by
  obtain ⟨C, r, hC, hr, H⟩ := p.le_mul_pow_of_radius_pos h
  let s : ℝ≥0 := ⟨(2 * r)⁻¹, by positivity⟩
  have hs : 0 < (s : ℝ≥0∞) := ENNReal.coe_pos.mpr (show 0 < (2 * r)⁻¹ by positivity)
  refine hs.trans_le ((quotient p v).le_radius_of_bound (C * r * ‖v‖) fun m => ?_)
  have hm : (m : ℝ) + 1 ≤ 2 ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    _ ≤ 2 ^ m * (C * r ^ (m + 1) * ‖v‖) * (s : ℝ) ^ m := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (bound p v m).trans
      exact mul_le_mul hm (mul_le_mul_of_nonneg_right (H _) (norm_nonneg _))
        (by positivity) (by positivity)
    _ = C * r * ‖v‖ := by
      change 2 ^ m * (C * r ^ (m + 1) * ‖v‖) * ((2 * r)⁻¹) ^ m = _
      rw [pow_succ, inv_pow, mul_pow]
      field_simp

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
