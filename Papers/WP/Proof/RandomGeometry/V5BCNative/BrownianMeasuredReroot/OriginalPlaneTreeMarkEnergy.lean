import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeActiveCoefficients

/-! Conditional variance of a marked label increment on the actual Dyck contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
open WP.V5.Brownian.BC.OrdinaryOffspring OddBridge

variable {m : ℕ}
local notation "Slot" => Fin (2 * m + 1)
local notation "N" => (2 * m + 1 : ℕ)

/-- The spatial step normalization from variance two thirds per edge. -/
def scale (m : ℕ) := Real.sqrt (3 / 2 * OddBridge.ratio m)

theorem scale_pos (m : ℕ) : 0 < scale m :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (ratio_pos m))

theorem scale_sq (m : ℕ) : scale m ^ 2 = 3 / 2 * OddBridge.ratio m :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (ratio_pos m).le)

def weights (q : PlaneShape m) (i j : Slot) (r : Fin m) :=
  scale m * (coeffs q j r - coeffs q i r)

private theorem diag (hm : 0 < m) (q : PlaneShape m) (i : Slot) :
    ∑ r, coeffs q i r * coeffs q i r = (planeDyckPrefixHeight q.val i.val : ℝ) := by
  apply coeffs_cov hm q i i i le_rfl le_rfl
  intro k hik hki
  rw [le_antisymm hik hki]

theorem weight_cost (hm : 0 < m) {L : ℝ} (w : OddBridge m)
    (hw : w.rootedPath.1 ∈ actualMarkedArityMeshBounded L) (hL : 0 ≤ L)
    (k : ℕ) (i j : Slot) (hij : i ≤ j)
    (hgap : (j.val : ℝ) - i.val ≤ (N : ℝ) * (1 / 32 : ℝ) ^ k) :
    ∑ r, weights (vervaat m w).1 i j r ^ 2 ≤ 390 * L * (1 / 2 : ℝ) ^ k := by
  let q := (vervaat m w).1
  let h (a : Slot) := planeDyckPrefixHeight q.val a.val
  have hi : i ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨le_rfl, hij⟩
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image (Finset.Icc i j) h ⟨i, hi⟩
  obtain ⟨hil, hlj⟩ := Finset.mem_Icc.mp hl
  have hc := coeffs_cov hm q i j l hil hlj
    (fun r hir hrj => hmin r (Finset.mem_Icc.mpr ⟨hir, hrj⟩))
  have he (r : Fin m) : weights q i j r ^ 2 =
      scale m ^ 2 * ((coeffs q i r * coeffs q i r + coeffs q j r * coeffs q j r) -
        2 * (coeffs q i r * coeffs q j r)) := by unfold weights; ring
  change ∑ r, weights q i j r ^ 2 ≤ _
  simp_rw [he, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [scale_sq, diag hm, diag hm, ← Finset.mul_sum, hc]
  have ha := (abs_le.mp (dyck_modulus w hw hL k i l hil
    ((sub_le_sub_right (Nat.cast_le.mpr (Fin.le_def.mp hlj)) _).trans hgap))).1
  have hb := (abs_le.mp (dyck_modulus w hw hL k l j hlj
    ((sub_le_sub_left (Nat.cast_le.mpr (Fin.le_def.mp hil)) _).trans hgap))).2
  unfold q
  linarith

/-- Interpolation errors are small at fine mesh scales even below one time step. -/
theorem fractional_bound (m k : ℕ) :
    (2 * scale m * min 1 (((2 * m : ℕ) : ℝ) * (1 / 32 : ℝ) ^ k)) ^ 2 ≤
      6 * (1 / 2 : ℝ) ^ k := by
  let d := min 1 (((2 * m : ℕ) : ℝ) * (1 / 32 : ℝ) ^ k)
  have hd : 0 ≤ d := by unfold d; positivity
  have h₁ : d ≤ 1 := min_le_left _ _
  have h₂ : (d ^ 2) ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) * (1 / 32 : ℝ) ^ k := by
    have hd' : d ^ 2 ≤ d := by rw [sq]; exact mul_le_of_le_one_right hd h₁
    have he : (d ^ 2) ^ 2 ≤ d ^ 2 := by
      rw [sq (d ^ 2)]
      exact mul_le_of_le_one_right (sq_nonneg _) (hd'.trans h₁)
    exact he.trans (hd'.trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity))))
  have hn : 0 < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have h : OddBridge.ratio m * d ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ratio_sq, ← pow_mul (1 / 2 : ℝ), Nat.mul_comm k 2, pow_mul]
    apply (inv_mul_le_iff₀ hn).mpr
    exact h₂.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hn.le)
  change (2 * scale m * d) ^ 2 ≤ _
  rw [mul_pow, mul_pow, scale_sq]
  linarith

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
