import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapStarPrefactor
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCutIntegralBound

/-! Boundary volumes and the root coefficient in the nonstar bound of P.1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.DenseAllrCutCode

open Set MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseCapCount WP.V5.DenseShifts
open scoped BigOperators ENNReal

universe u v

private theorem cut_volumeProduct_upper_keep_all (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) {n r : ℕ} (D : MulticurveCutData n r)
    (hst : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hroot : ∀ c, 0 < D.genus c → 1 ≤ D.boundaryCount c)
    (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    D.volumeProduct G x ≤ Real.exp (∑ i, x i) *
      ∏ c, volumeModel P (D.genus c) (D.boundaryCount c) := by
  classical
  have hb (c : Fin D.components) :
      wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c) ≤
        Real.exp ((∑ j, D.boundaryLengths x c j) / 2) *
          volumeModel P (D.genus c) (D.boundaryCount c) := by
    by_cases hc : D.genus c = 0
    · have hbc : 3 ≤ D.boundaryCount c := by have hs := hst c; unfold Stable at hs; omega
      have h := wpVolume_genus_zero_boundary_upper P G _ hbc _
        (multicurve_boundaryLengths_nonneg D x hx c)
      rw [WP.Geometry.cuspVolume_eq_volumeModel P G 0 _ (by unfold Stable; omega)] at h
      simpa only [hc] using h
    · exact generalPlanar_root_volume_upper P G _ _ (by omega) (hroot c (by omega)) _
        (multicurve_boundaryLengths_nonneg D x hx c)
  calc
    _ ≤ ∏ c : Fin D.components, Real.exp ((∑ j, D.boundaryLengths x c j) / 2) *
          volumeModel P (D.genus c) (D.boundaryCount c) := by
      unfold MulticurveCutData.volumeProduct
      exact Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun c _ => hb c)
    _ = _ := by rw [Finset.prod_mul_distrib, multicurve_boundary_exp_product]

/-- Physical score-box bound preserving the zero-boundary factors at every
vertex, including all actual local planar boundary counts. -/
theorem actual_cut_window_upper_keep_all (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) {n r : ℕ} (D : MulticurveCutData n r)
    (hst : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hroot : ∀ c, 0 < D.genus c → 1 ≤ D.boundaryCount c)
    (I : Fin r → Set ℝ) (L : ℝ) (hL : 0 ≤ L) (hsub : ∀ i, I i ⊆ Icc 0 L) :
    (∫⁻x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
      pantsWindowTest I x * ENNReal.ofReal (D.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i)) ≤
      ENNReal.ofReal (Real.exp ((r:ℝ) * L) *
        (∏ c, volumeModel P (D.genus c) (D.boundaryCount c)) * (L ^ 2 / 2) ^ r) := by
  have hprod : 0 ≤ ∏ c, volumeModel P (D.genus c) (D.boundaryCount c) := by
    apply Finset.prod_nonneg
    intro c _
    have hc : 1 ≤ D.boundaryCount c := by
      by_cases h : D.genus c = 0
      · have hs := hst c
        unfold Stable at hs
        omega
      · exact hroot c (by omega)
    exact (diagonal_volume_pos_nonempty P _ _ hc (hst c)).le
  apply physical_window_lintegral_le_const _ I L _ hL (mul_nonneg (Real.exp_pos _).le hprod) hsub
  intro x hx
  have hsum : (∑ i, x i) ≤ (r : ℝ) * L := by
    calc
      _ ≤ ∑ _ : Fin r, L := Finset.sum_le_sum (fun i _ => (hx i).2)
      _ = _ := by simp
  exact (cut_volumeProduct_upper_keep_all P G D hst hroot x (fun i => (hx i).1)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum) hprod)

/-- Exact labelled-cusp root factor for a rooted cut of degree `d`,
using the original growing-cusp coefficient shift. -/
theorem cap_nonstar_root_factor_eq (P : PsiTheory) (g n K d : ℕ)
    (hg : 2 ≤ g) (hn : 2 ≤ n) (hd : 1 ≤ d) (hKd : d ≤ K) (hKn : K ≤ n) :
    (n.descFactorial K : ℝ) *
        (volumeModel P g (n - K + d) / volumeModel P g n) =
      ((n : ℝ) * ((n - K + (d-1)).descFactorial (d-1) : ℝ)) *
        (primitiveSaddleX g n / (2 * Real.pi ^ 2)) ^ (K-d) *
        shiftedRatio P g n (K-d) := by
  let x := primitiveSaddleX g n
  let A := 2 * Real.pi^2
  let f := fun m => realCoeff (iteratedDeriv 1 (Phi P g)) m
  have hA : A ≠ 0 := by dsimp only [A]; positivity
  have hx : x ≠ 0 := (general_planar_saddle_mem g n (by omega) hn).1.ne'
  have hF : f (n-1) ≠ 0 := by
    dsimp only [f]
    rw [marked_one_realCoeff_volume, Nat.sub_add_cancel (show 1 ≤ n by omega)]
    exact (div_pos (diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable; omega))
      (by positivity)).ne'
  have he := cap_star_root_coefficient P g n K (d-1) hg (by omega) hKn
  have hd' : d-1+1 = d := by omega
  rw [show n-K+(d-1)+1 = n-K+d by omega, hd'] at he
  rw [he]
  unfold shiftedRatio
  rw [show n-1-(K-d) = n-K+(d-1) by omega]
  rw [div_pow]
  change (n : ℝ) * ((n - K + (d-1)).descFactorial (d-1) : ℝ) / A^(K-d) *
      (f (n-K+(d-1)) / f (n-1)) = _
  change _ = (n : ℝ) * ((n - K + (d-1)).descFactorial (d-1) : ℝ) *
    (x^(K-d)/A^(K-d)) * (f (n-K+(d-1))/(x^(K-d)*f (n-1)))
  field_simp [hA, hx, hF]

theorem cap_nonstar_root_factor_le (P : PsiTheory) (g n K d : ℕ)
    (hg : 2 ≤ g) (hn : 2 ≤ n) (hd : 1 ≤ d) (hKd : d ≤ K) (hKn : K ≤ n)
    (hshift : shiftedRatio P g n (K-d) ≤ 2) :
    (n.descFactorial K : ℝ) *
        (volumeModel P g (n - K + d) / volumeModel P g n) ≤
      2 * (n : ℝ) ^ d * (primitiveSaddleX g n / (2 * Real.pi ^ 2)) ^ (K-d) := by
  have hx : 0 < primitiveSaddleX g n := (general_planar_saddle_mem g n (by omega) hn).1
  have ha : (0 : ℝ) ≤ (n : ℝ) * ((n - K + (d-1)).descFactorial (d-1) : ℝ) := by positivity
  have hp : 0 ≤ (primitiveSaddleX g n / (2 * Real.pi ^ 2)) ^ (K-d) := by positivity
  have hlabel : ((n - K + (d-1)).descFactorial (d-1) : ℝ) ≤ (n : ℝ)^(d-1) := by
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  rw [cap_nonstar_root_factor_eq P g n K d hg hn hd hKd hKn]
  calc
    _ ≤ (n : ℝ) * ((n - K + (d-1)).descFactorial (d-1) : ℝ) *
        (primitiveSaddleX g n / (2 * Real.pi ^ 2)) ^ (K-d) * 2 :=
      mul_le_mul_of_nonneg_left hshift (mul_nonneg ha hp)
    _ ≤ (n : ℝ) * (n : ℝ)^(d-1) *
        (primitiveSaddleX g n / (2 * Real.pi ^ 2)) ^ (K-d) * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlabel (Nat.cast_nonneg _)) hp) (by norm_num)
    _ = _ := by
      have hnPow : (n : ℝ)^d = (n : ℝ)^(d-1) * n := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hnPow]
      ring

end WP.V5.DenseAllrCutCode
