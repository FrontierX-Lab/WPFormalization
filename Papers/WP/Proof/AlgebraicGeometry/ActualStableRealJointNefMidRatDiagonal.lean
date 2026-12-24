import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatGather
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidRatMass

/-! Collect the powers of D on the two different splitting ranges. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

theorem scaled_cast {z x : ℕ} {a : ℚ} (h : a = (x : ℚ) / ((H : ℚ) * (D : ℚ) ^ z)) :
    (x : ℚ) = (H : ℚ) * (D : ℚ) ^ z * a := by
  have hp : 0 < (H : ℚ) := by norm_num [H]
  have hd : 0 < (D : ℚ) := by norm_num [D]
  exact ((eq_div_iff (by positivity : (H : ℚ) * D ^ z ≠ 0)).mp h).symm.trans (mul_comm _ _)

theorem bm_scaled (g N : ℕ) (hg : 11 ≤ g) (ht : g < 24) (hn : 4 ≤ N)
    (hb : ∀ h i, 1 ≤ h → h ≤ 22 → 2 ≤ i →
      b h i = (bn h i : ℚ) / ((H : ℚ) * (D : ℚ) ^ (3 * h - i))) :
    (bmn g N : ℚ) = (H : ℚ) ^ 2 * (D : ℚ) ^ (3 * g - 1 - N) * bm g N := by
  unfold bmn bm
  rw [Finset.mul_sum]
  refine sn_icc (by decide) (by omega) ?_
  intro h hh
  rw [Finset.mul_sum]
  refine sn_icc (by decide) (by omega) ?_
  intro i hi
  have h₁ := scaled_cast (hb (h + 1) (i + 2) (by omega) (by omega) (by omega))
  have h₂ := scaled_cast (hb (g - (h + 1)) (N - (i + 2) + 1) (by omega) (by omega) (by omega))
  refine gather h₁ h₂ ?_
  by_cases hu : i + 2 ≤ 3 * (h + 1)
  · by_cases hv : N - (i + 2) + 1 ≤ 3 * (g - (h + 1))
    · exact Or.inr (Or.inr (by omega))
    exact Or.inr (Or.inl (by simp only [bn, b, ite_eq_right hv, and_self]))
  exact Or.inl (by simp only [bn, b, ite_eq_right hu, and_self])

theorem wm_scaled (g N : ℕ) (hg : 11 ≤ g) (ht : g < 24) (hn : 4 ≤ N)
    (hw : ∀ h i, 2 ≤ h → h ≤ 22 → 2 ≤ i →
      w h i = (wn h i : ℚ) / ((H : ℚ) * (D : ℚ) ^ (3 * h - 2 - i))) :
    (wmn g N : ℚ) = (H : ℚ) ^ 2 * (D : ℚ) ^ (3 * g - 1 - N) * wm g N := by
  unfold wmn wm
  rw [Finset.mul_sum]
  refine sn_icc (by decide) (by omega) ?_
  intro h hh
  rw [Finset.mul_sum]
  refine sn_icc (by decide) (by omega) ?_
  intro i hi
  have h₁ := scaled_cast (hw (h + 2) (i + 2) (by omega) (by omega) (by omega))
  have h₂ := scaled_cast (hw (g + 1 - (h + 2)) (N - (i + 2)) (by omega) (by omega) (by omega))
  refine gather h₁ h₂ ?_
  by_cases hu : i + 2 ≤ 3 * (h + 2) - 2
  · by_cases hv : N - (i + 2) ≤ 3 * (g + 1 - (h + 2)) - 2
    · exact Or.inr (Or.inr (by omega))
    exact Or.inr (Or.inl (by simp only [wn, w, ite_eq_right hv, and_self]))
  exact Or.inl (by simp only [wn, w, ite_eq_right hu, and_self])

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
