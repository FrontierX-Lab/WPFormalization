import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarWeights
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarVolume

/-! Exact label-factorial and volume normalization for the P.1 cut trees. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.DenseAllrCutCode

open WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open scoped BigOperators

/-- The zero-boundary product on one rooted cut histogram, multiplied by
its exact number of original cusp allocations. The local stability
inequality preserves the nonnegative shift in the root coefficient and
the dimension powers cancel to the physical factor `P⁻ʳ`. -/
theorem cap_nonstar_histogram_normalization_le (P : PsiTheory) (g n r d : ℕ)
    (hg : 2 ≤ g) (hn : 2 ≤ n) (hd : 1 ≤ d) (hdr : d ≤ r)
    (c : Fin r → ℕ) (hc : ∑ i, c i = r-d)
    (h : Fin (r+1) → ℕ) (K : ℕ) (hK : K = ∑ i : Fin r, h i.succ) (hnK : h 0+K=n)
    (hst : ∀ i : Fin r, 3 ≤ h i.succ+c i+1) (A : ℝ)
    (hmark : ∀ i : Fin r, c i=0 → A ≤ denseEpsilon g n * ((h i.succ : ℝ)-1))
    (hshift : shiftedRatio P g n (K-d) ≤ 2) :
    (n.factorial : ℝ) / (∏ v, ((h v).factorial : ℝ)) *
        (volumeModel P g (h 0+d) * ∏ i : Fin r, volumeModel P 0 (h i.succ+c i+1)) /
          volumeModel P g n ≤
      2 * (n : ℝ)^d / (physicalP^r * (primitiveSaddleX g n)^d) *
        ∏ i : Fin r, planarVertexWindowWeight P (c i) (h i.succ) (primitiveSaddleX g n) A := by
  let x := primitiveSaddleX g n
  let V := fun i : Fin r => volumeModel P 0 (h i.succ+c i+1)
  let f := fun i : Fin r => ((h i.succ).factorial : ℝ)
  let δ := fun i : Fin r => dimension 0 (h i.succ+c i+1)
  let W := fun i : Fin r => planarVertexWindowWeight P (c i) (h i.succ) x A
  have hx : 0 < x := (general_planar_saddle_mem g n (by omega) hn).1
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hKn : K ≤ n := by omega
  have hdim (i : Fin r) : δ i + 2 = h i.succ+c i := by
    have hi := hst i
    unfold δ dimension
    omega
  have hD : (∑ i, δ i)+(r+d)=K := by
    have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin r)) = Finset.univ)
      (fun i _ => hdim i)
    have htwo : (∑ _ : Fin r, (2:ℕ)) = 2*r := by simp [Nat.mul_comm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hK, hc, htwo] at hs
    omega
  have hKd : d ≤ K := by omega
  have hlabNat : n.factorial = (h 0).factorial * n.descFactorial K := by
    have hh := Nat.factorial_mul_descFactorial hKn
    rw [show n-K=h 0 by omega] at hh
    exact hh.symm
  have hlab : (n.factorial : ℝ) = ((h 0).factorial : ℝ) * (n.descFactorial K : ℝ) := by
    exact_mod_cast hlabNat
  have hf (i : Fin r) : 0 < f i := by dsimp only [f]; positivity
  have hlabel : (n.factorial : ℝ) / (∏ v, ((h v).factorial : ℝ)) =
      (n.descFactorial K : ℝ) / ∏ i : Fin r, f i := by
    rw [Fin.prod_univ_succ, hlab]
    change ((h 0).factorial : ℝ) * (n.descFactorial K : ℝ) /
      (((h 0).factorial : ℝ) * ∏ i, f i) = _
    rw [mul_div_mul_left _ _ (by positivity : ((h 0).factorial : ℝ) ≠ 0)]
  have hW (i : Fin r) : 0 ≤ W i := planarVertexWindowWeight_nonneg P _ _ x A hx.le
  have hV (i : Fin r) : 0 ≤ V i := volumeModel_nonneg_nonempty P 0 _ (by omega)
  have hver (i : Fin r) : V i / f i * x^(h i.succ) = physicalP^(δ i) * W i := by
    have hno : ¬(c i=0 ∧ ¬ A ≤ (1 - x/xCritical)*((h i.succ : ℝ)-1)) := by
      rintro ⟨hi, hn⟩
      exact hn (hmark i hi)
    dsimp only [V, f, W, δ]
    rw [planarVertexWindowWeight, ite_eq_right hno, planarVertexWeight_eq_volume]
    rw [show h i.succ+(c i+1)=h i.succ+c i+1 by omega]
    field_simp [hP.ne']
  have hpv : (∏ i : Fin r, V i / f i) * x^K =
      physicalP^(∑ i, δ i) * ∏ i : Fin r, W i := by
    calc
      _ = ∏ i : Fin r, (V i / f i * x^(h i.succ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hK]
      _ = ∏ i : Fin r, physicalP^(δ i) * W i :=
        Finset.prod_congr rfl (fun i _ => hver i)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hprod : (∏ i : Fin r, V i / f i) =
      physicalP^(∑ i, δ i) * (∏ i : Fin r, W i) / x^K :=
    (eq_div_iff (pow_pos hx K).ne').mpr hpv
  have hroot := cap_nonstar_root_factor_le P g n K d hg hn hd hKd hKn hshift
  change (n.factorial : ℝ) / (∏ v, ((h v).factorial : ℝ)) *
      (volumeModel P g (h 0+d) * ∏ i : Fin r, V i) / volumeModel P g n ≤
    2 * (n : ℝ)^d / (physicalP^r * x^d) * ∏ i : Fin r, W i
  calc
    _ = ((n.descFactorial K : ℝ) * (volumeModel P g (n-K+d) / volumeModel P g n)) *
        ∏ i : Fin r, V i / f i := by
      rw [hlabel, Finset.prod_div_distrib, show n-K=h 0 by omega]
      ring
    _ ≤ (2 * (n : ℝ)^d * (x/physicalP)^(K-d)) * ∏ i : Fin r, V i / f i :=
      mul_le_mul_of_nonneg_right hroot
        (Finset.prod_nonneg (fun i _ => div_nonneg (hV i) (hf i).le))
    _ = _ := by
      have hPp : physicalP^(K-d) = physicalP^r * physicalP^(∑ i, δ i) := by
        rw [← pow_add]
        congr 1
        omega
      have hxp : x^K = x^(K-d) * x^d := by rw [← pow_add, Nat.sub_add_cancel hKd]
      rw [hprod, div_pow, hPp, hxp]
      field_simp [hx.ne', hP.ne']

end WP.V5.DenseAllrCutCode
