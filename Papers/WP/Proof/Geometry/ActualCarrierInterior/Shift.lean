import Papers.WP.Proof.Geometry.ActualCarrierWall.Source
import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierInterior
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial

theorem offDiagonal_zero_of_preserves_axis (M : SL(2, ℝ))
    (htrace : 2 ≤ |Matrix.trace M.val|) (hzero : ∀ t : ℝ, (M • axis t).re = 0) :
    M 0 1 = 0 ∧ M 1 0 = 0 := by
  have hpoly (u : ℝ) : M 0 0 * M 1 0 * Real.exp u ^ 2 + M 0 1 * M 1 1 = 0 := by
    have he : M 0 0 * M 1 0 * Real.exp u + M 0 1 * M 1 1 / Real.exp u = 0 := by
      rw [← WP.Geometry.HyperbolicCollar.smul_axis_re_div_im, hzero, zero_div]
    have hh := congrArg (fun x : ℝ => x * Real.exp u) he
    simpa only [add_mul, div_mul_cancel₀ _ (Real.exp_ne_zero _), zero_mul, pow_two, mul_assoc] using hh
  have h0 := hpoly 0
  have h2 := hpoly (Real.log 2)
  rw [Real.exp_zero] at h0
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h2
  have hac : M 0 0 * M 1 0 = 0 := by nlinarith only [h0, h2]
  have hbd : M 0 1 * M 1 1 = 0 := by nlinarith only [h0, h2]
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using M.property
  by_cases hc : M 1 0 = 0
  · have hd : M 1 1 ≠ 0 := by intro hd; rw [hc, hd] at hdet; norm_num at hdet
    exact ⟨(mul_eq_zero.mp hbd).resolve_right hd, hc⟩
  · have ha : M 0 0 = 0 := (mul_eq_zero.mp hac).resolve_right hc
    have hb : M 0 1 ≠ 0 := by intro hb; rw [ha, hb] at hdet; norm_num at hdet
    have hd : M 1 1 = 0 := (mul_eq_zero.mp hbd).resolve_left hb
    have htr : Matrix.trace M.val = 0 := by simp only [Matrix.trace_fin_two, ha, hd, add_zero]
    rw [htr, abs_zero] at htrace
    norm_num at htrace

/-- Every ACTUAL free-group element preserving a full axis is a real
translation on it. The potential reversing elliptic element is excluded by
the PROVED free-action trace bound; no trace-sign convention is imposed. -/
theorem shift_of_line_preservation (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (d : Γ) (P : SL(2, ℝ))
    (hpres : ∀ t : ℝ, (d : SL(2, ℝ)) • conjugateAxis P t ∈ range (conjugateAxis P)) :
    ∃ r : ℝ, ∀ t : ℝ, (d : SL(2, ℝ)) • conjugateAxis P t = conjugateAxis P (t + r) := by
  let M : SL(2, ℝ) := P⁻¹ * d * P
  have ht : 2 ≤ |Matrix.trace M.val| := by
    have he := trace_conjugate (d : SL(2, ℝ)) P⁻¹
    simp only [inv_inv] at he
    change 2 ≤ |Matrix.trace (P⁻¹ * (d : SL(2, ℝ)) * P).val|
    rw [he]
    exact FreeLoops.abs_trace_ge_two Γ d
  have hz : ∀ t : ℝ, (M • axis t).re = 0 := by
    intro t
    obtain ⟨r, hr⟩ := hpres t
    have he : M • axis t = axis r := by
      simpa only [M, conjugateAxis, mul_smul, inv_smul_smul] using
        (congrArg (fun x : ℍ => P⁻¹ • x) hr).symm
    rw [he, axis_re]
  obtain ⟨hb, hc⟩ := offDiagonal_zero_of_preserves_axis M ht hz
  refine ⟨Real.log (M 0 0 ^ 2), fun t => ?_⟩
  have he := WP.Geometry.HyperbolicBoundary.smul_axis_of_offDiagonal_zero M hb hc t
  simpa only [M, conjugateAxis, mul_smul, smul_inv_smul] using congrArg (fun x : ℍ => P • x) he

end WP.V5.Stage1.CarrierInterior
