import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossEntry
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextCrossRows

/-! Bounds for the disconnected convolution of the highest one-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

theorem cross_rows {T : ℝ → ℕ → ℝ} (L : CrossModel T)
    {p q A B C r s P : ℝ} {d e m N : ℕ} {w f u : ℕ → ℝ}
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : 1 ≤ C) (hc' : C = (d : ℝ) - 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (he : d + e = N + m) (hm : (m : ℝ) ≤ A + B)
    (hw : CrossWeight N w) (hf : CrossRow T p A r d f) (hu : CrossRow T q B s e u)
    (hx : crossLeft p A B C + crossRight q A B ≤ P) :
    crossDiag N w f u ≤ C * r * s * (1 - m / (A + B)) * T P m := by
  obtain ⟨hl, ht⟩ := cross_nonneg ha hb hc hp hq
  have hR : 0 ≤ C * r * s * (1 - m / (A + B)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hr) hs)
      (sub_nonneg.mpr ((div_le_one (by linarith : 0 < A + B)).mpr hm))
  refine le_trans (cross_diag_estimate (d := d) L hl ht hR ?_)
    (mul_le_mul_of_nonneg_left (L.mono (add_nonneg hl ht) hx m) hR)
  intro i hi h₁ h₂
  obtain ⟨hw₀, hw₁, _⟩ := hw i hi
  rw [Finset.mem_Icc] at hi
  obtain ⟨hf₀, hf₁⟩ := hf i hi.1
  obtain ⟨hu₀, hu₁⟩ := hu (N - i) (by omega)
  obtain ⟨hd, hm₁, hf'⟩ := hf₁ h₁
  obtain ⟨he', hm₂, hu'⟩ := hu₁ h₂
  have hW : w i ≤ C - ((d - i : ℕ) : ℝ) := by
    rw [Nat.cast_sub hd]
    linarith
  have h := cross_entry_bound L ha hb hc hp hq hr hs hm₁ hm₂ hw₀ hW hf₀ hu₀ hf' hu'
  rw [show d - i + (e - (N - i)) = m by omega, show e - (N - i) = m - (d - i) by omega] at h
  exact ⟨hd, by omega, h⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
