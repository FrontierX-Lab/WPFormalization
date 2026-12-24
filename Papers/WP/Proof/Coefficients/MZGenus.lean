import Papers.WP.Proof.Coefficients.MZCusp
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextDoubleLow

/-! Explicit bounds on consecutive two-marked volumes from shifted KdV. -/
noncomputable section
set_option autoImplicit false
namespace WP.Coefficients.MZ

open Finset

def factor (g : ℕ) : ℝ := (2*(g:ℝ)-2)*(2*(g:ℝ)-1)

def sep (P : PsiTheory) (g p : ℕ) : ℝ :=
  ∑ j ∈ range (g+1), U P j p * U P (g-j) p

theorem factor_ge {g : ℕ} (hg : 2 ≤ g) : 2 * ((g:ℝ) + 1) ≤ factor g := by
  have hh : (2:ℝ) ≤ g := by exact_mod_cast hg
  unfold factor
  nlinarith

theorem factor_pos {g : ℕ} (hg : 2 ≤ g) : 0 < factor g :=
  lt_of_lt_of_le (by positivity) (factor_ge hg)

theorem factor_growth {g j : ℕ} (hj : 2 ≤ j) (hg : 2 * j ≤ g + 1) :
    10 * factor j ≤ 3 * factor g := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hg' : 2*(j:ℝ) ≤ g + 1 := by exact_mod_cast hg
  unfold factor
  have he : (2*(2*(j:ℝ)-2)) * (5/3*(2*(j:ℝ)-1)) ≤
      (2*(g:ℝ)-2)*(2*(g:ℝ)-1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith only [he]

theorem two_cusps (P : PsiTheory) {g p n : ℕ}
    (hg : 1 ≤ g) (hs : Stable g p) (h : 2 * n = 2 * g + p) :
    49 * factor n * U P g p ≤ U P g (p+2) ∧
      U P g (p+2) ≤ 100 * factor n * U P g p := by
  have hs' : Stable g (p+1) := by unfold Stable at hs ⊢; omega
  have h₀ : (complexity g p : ℝ) = 2*(n:ℝ)-2 := by
    have hc : complexity g p + 2 = 2*n := by unfold complexity; unfold Stable at hs; omega
    exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast hc))
  have h₁ : (complexity g (p+1) : ℝ) = 2*(n:ℝ)-1 := by
    have hc : complexity g (p+1) + 1 = 2*n := by unfold complexity; unfold Stable at hs; omega
    exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast hc))
  obtain ⟨hl,hu⟩ := cusp_bounds P hg hs
  obtain ⟨hl',hu'⟩ := cusp_bounds P hg hs'
  unfold factor
  rw [← h₀, ← h₁]
  constructor
  · have hb := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 7 * (complexity g (p+1) : ℝ) by positivity)
    linarith only [hb,hl']
  · have hb := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 10 * (complexity g (p+1) : ℝ) by positivity)
    linarith only [hb,hu']

theorem two_step (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g) :
    12 * factor g * U P (g-1) 2 ≤ U P g 2 ∧
      U P g 2 ≤ 75/2 * factor g * U P (g-1) 2 + 9/4 * sep P g 2 := by
  have hk : normalized P g [1,0] 0 = U P (g-1) 4 / 4 + 3/2 * sep P g 2 := by
    simpa [sep, U] using shifted_kdv P g 2 (by omega) le_rfl 0 hzero
  have hmono : normalized P g [1,0] 0 ≤ U P g 2 :=
    normalized_cons_raise_le P g 0 [0] (by simp [Stable]; omega) 0 hzero
  have hrev : 2 * U P g 2 ≤ 3 * normalized P g [1,0] 0 :=
    WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.two_mark_ratio P hg
  have hs : 0 ≤ sep P g 2 := sum_nonneg fun j _ =>
    mul_nonneg (u_nonneg P j 2 (by decide)) (u_nonneg P (g-j) 2 (by decide))
  have hbase := mul_nonneg (factor_pos hg).le (u_nonneg P (g-1) 2 (by decide))
  have hc := two_cusps P (g := g-1) (p := 2) (n := g) (by omega)
    (by unfold Stable; omega) (by omega)
  constructor
  · linarith only [hbase, hc.1, hs, hk, hmono]
  · linarith only [hbase, hc.2, hk, hrev]

theorem genus_one (P : PsiTheory) : U P 1 2 ≤ 21/10 := by
  have hb := (cusp_bounds P (g := 1) (p := 1) le_rfl (by decide)).2
  have he : U P 1 1 = WP.theta 0 1 / 8 := (initial_amplitudes P 0 hzero).2.2
  rw [he, show complexity 1 1 = 1 by rfl, Nat.cast_one] at hb
  nlinarith [kernel_one.2, Real.pi_lt_d4, Real.pi_pos]

end WP.Coefficients.MZ
