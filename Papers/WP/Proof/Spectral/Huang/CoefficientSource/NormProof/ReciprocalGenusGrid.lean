import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false

open Set

namespace WP.V5.Spectral

/-- Each positive point in the interval is at most one reciprocal spacing
below an actual integer genus at or above the common threshold. -/
theorem reciprocalGenusGrid_neighbor (G : ℕ) (hG : 0 < G) {x : ℝ}
    (hx : 0 < x) (hxG : x ≤ (G : ℝ)⁻¹) :
    ∃ k : ℕ, G ≤ k ∧ x ≤ (k : ℝ)⁻¹ ∧ (k : ℝ)⁻¹ - x ≤ ((G : ℝ) ^ 2)⁻¹ := by
  let k := ⌊x⁻¹⌋₊
  have hGpos : 0 < (G : ℝ) := by exact_mod_cast hG
  have hGinv : (G : ℝ) ≤ x⁻¹ := by
    have h := (inv_le_inv₀ (inv_pos.mpr hGpos) hx).2 hxG
    simpa only [inv_inv] using h
  have hGk : G ≤ k := (Nat.le_floor_iff (inv_nonneg.mpr hx.le)).2 hGinv
  have hGkR : (G : ℝ) ≤ (k : ℝ) := by exact_mod_cast hGk
  have hk : 0 < (k : ℝ) := hGpos.trans_le hGkR
  have hk1 : 0 < (k : ℝ) + 1 := by linarith
  have hUpper : x ≤ (k : ℝ)⁻¹ := by
    have h := (inv_le_inv₀ (inv_pos.mpr hx) hk).2 (Nat.floor_le (inv_nonneg.mpr hx.le))
    simpa only [inv_inv] using h
  have hLower : ((k : ℝ) + 1)⁻¹ ≤ x := by
    have h := (inv_le_inv₀ hk1 (inv_pos.mpr hx)).2 (Nat.lt_floor_add_one x⁻¹).le
    simpa only [inv_inv] using h
  refine ⟨k, hGk, hUpper, ?_⟩
  calc
    (k : ℝ)⁻¹ - x ≤ (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ := sub_le_sub_left hLower _
    _ = ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by field_simp [hk.ne', hk1.ne'] <;> ring
    _ ≤ ((G : ℝ) ^ 2)⁻¹ := by
      apply inv_anti₀ (sq_pos_of_pos hGpos)
      rw [pow_two]
      exact mul_le_mul hGkR (by linarith) hGpos.le hk.le

/-- Supremum on the interval is controlled by values at actual reciprocal
integer genera and zero when the Lipschitz bound is small enough there. -/
theorem reciprocalGenusGrid_interval_bound (F : ℝ → ℝ) (G : ℕ) (hG : 0 < G)
    (M C : ℝ) (hC : C ≤ (G : ℝ) ^ 2 / 2)
    (hBdd : BddAbove ((fun x => |F x|) '' Icc 0 (G : ℝ)⁻¹))
    (hZero : |F 0| ≤ M) (hGrid : ∀ k : ℕ, G ≤ k → |F (k : ℝ)⁻¹| ≤ M)
    (hLip : ∀ x ∈ Icc 0 (G : ℝ)⁻¹, ∀ y ∈ Icc 0 (G : ℝ)⁻¹,
      |F x - F y| ≤ C * sSup ((fun x => |F x|) '' Icc 0 (G : ℝ)⁻¹) * |x - y|) :
    sSup ((fun x => |F x|) '' Icc 0 (G : ℝ)⁻¹) ≤ 2 * M := by
  let S := sSup ((fun x => |F x|) '' Icc 0 (G : ℝ)⁻¹)
  have hGp : 0 < (G : ℝ) := by exact_mod_cast hG
  have hZeroMem : (0 : ℝ) ∈ Icc 0 (G : ℝ)⁻¹ := ⟨le_rfl, inv_nonneg.mpr hGp.le⟩
  have hS : 0 ≤ S := (abs_nonneg (F 0)).trans (le_csSup hBdd ⟨0, hZeroMem, rfl⟩)
  have hVal (x : ℝ) (hx : x ∈ Icc 0 (G : ℝ)⁻¹) : |F x| ≤ M + S / 2 := by
    rcases eq_or_lt_of_le hx.1 with h0 | hx'
    · rw [← h0]
      linarith only [hZero, hS]
    obtain ⟨k, hk, hUpper, hNear⟩ := reciprocalGenusGrid_neighbor G hG hx' hx.2
    have hkG : (G : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkpos : 0 < (k : ℝ) := hGp.trans_le hkG
    have hkMem : (k : ℝ)⁻¹ ∈ Icc 0 (G : ℝ)⁻¹ :=
      ⟨inv_nonneg.mpr hkpos.le, inv_anti₀ hGp hkG⟩
    have hAbs : |x - (k : ℝ)⁻¹| ≤ ((G : ℝ) ^ 2)⁻¹ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hUpper), neg_sub]
      exact hNear
    have hw : |F x - F (k : ℝ)⁻¹| ≤ S / 2 := by
      calc
        _ ≤ C * S * |x - (k : ℝ)⁻¹| := hLip x hx _ hkMem
        _ ≤ (((G : ℝ) ^ 2 / 2) * S) * |x - (k : ℝ)⁻¹| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hS) (abs_nonneg _)
        _ ≤ (((G : ℝ) ^ 2 / 2) * S) * ((G : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hAbs (by positivity)
        _ = S / 2 := by field_simp [hGp.ne'] <;> ring
    have hTri : |F x| ≤ |F x - F (k : ℝ)⁻¹| + |F (k : ℝ)⁻¹| := by
      simpa only [sub_add_cancel] using abs_add_le (F x - F (k : ℝ)⁻¹) (F (k : ℝ)⁻¹)
    linarith only [hTri, hw, hGrid k hk]
  have hSup : S ≤ M + S / 2 := by
    have hNonempty : ((fun x => |F x|) '' Icc 0 (G : ℝ)⁻¹).Nonempty :=
      ⟨|F 0|, 0, hZeroMem, rfl⟩
    apply csSup_le hNonempty
    rintro value ⟨x, hx, rfl⟩
    exact hVal x hx
  linarith only [hSup]

end WP.V5.Spectral
