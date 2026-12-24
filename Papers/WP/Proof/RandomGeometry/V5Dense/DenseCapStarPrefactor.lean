import Papers.WP.Proof.RandomGeometry.V5Dense.DenseUniformShift

/-! The exact P.1 ordered-disjoint prefactor and the uniform growing-cap
coefficient approximation at every fixed number of ordered slots. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseCapCount

open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open scoped Topology BigOperators

/-- The falling factorial of root cusp labels, divided by (n^r) for
(r+1) ordered disjoint caps with total cusp count (K). -/
def denseCapLabelFactor (n K r : ℕ) : ℝ :=
  ((n-K+r).descFactorial r : ℝ) / (n : ℝ)^r

private theorem cap_star_factorials (n K r : ℕ) (hK : K ≤ n) (hn : 1 ≤ n) :
    (n.descFactorial K : ℝ) * ((n-K+r).factorial : ℝ) =
      (n : ℝ) * ((n-1).factorial : ℝ) * ((n-K+r).descFactorial r : ℝ) := by
  have h1 := Nat.factorial_mul_descFactorial hK
  have h2 := Nat.factorial_mul_descFactorial (show r ≤ n-K+r by omega)
  rw [Nat.add_sub_cancel] at h2
  have h3 : n.factorial = n*(n-1).factorial := by
    simpa only [Nat.sub_add_cancel hn] using (Nat.factorial_succ (n-1))
  exact_mod_cast (show n.descFactorial K * (n-K+r).factorial =
      n * (n-1).factorial * (n-K+r).descFactorial r by rw [← h2, ← Nat.mul_assoc, mul_comm (n.descFactorial K),
        h1, h3])

/-- The exact ordered root factor behind P.1 for an arbitrary fixed rank.
The label bridge is retained even at a moving total number of cusps. -/
theorem cap_star_root_coefficient (P : PsiTheory) (g n K r : ℕ)
    (hg : 2 ≤ g) (hKr : r+1 ≤ K) (hKn : K ≤ n) :
    (n.descFactorial K : ℝ) *
        (volumeModel P g (n-K+r+1) / volumeModel P g n) =
      ((n : ℝ) * ((n-K+r).descFactorial r : ℝ) /
        (2*Real.pi^2)^(K-(r+1))) *
        (realCoeff (iteratedDeriv 1 (Phi P g)) (n-K+r) /
         realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  have hn : 1 ≤ n := by omega
  have hV := (diagonal_volume_pos_nonempty P g n hn (by unfold Stable; omega)).ne'
  have hP : 2*Real.pi^2 ≠ 0 := by positivity
  have hd : dimension g n = dimension g (n-K+r+1) + (K-(r+1)) := by
    unfold dimension
    omega
  rw [marked_one_realCoeff_volume, marked_one_realCoeff_volume, Nat.sub_add_cancel hn]
  rw [hd, pow_add (2*Real.pi^2)]
  field_simp [hV, hP]
  have hf := cap_star_factorials n K r hKn hn
  linear_combination volumeModel P g (n-K+r+1) * hf

/-- Exact factorization of the existing actual disjoint star normalization
by the genuine source coefficient shift and ordered root bridge. -/
theorem cap_star_relative_error_eq (P : PsiTheory) (g n r : ℕ) (k : Fin (r+1) → ℕ)
    (hg : 2 ≤ g) (hk : ∀ i, 2 ≤ k i) (hKn : (∑ i, k i) ≤ n) :
    let K := ∑ i, k i
    generalPlanarStarRelativeError P g n (r+1) k =
      denseCapLabelFactor n K r * shiftedRatio P g n (K-(r+1)) := by
  intro K
  have hKr : r+1 ≤ K := by
    calc
      r+1 = ∑ _ : Fin (r+1), 1 := by simp
      _ ≤ K := Finset.sum_le_sum (fun i _ => by have := hk i; omega)
  have hN : 2 ≤ n := by
    have h2 : 2*(r+1) ≤ K := by
      calc
        2*(r+1) = ∑ _ : Fin (r+1), 2 := by simp [mul_comm]
        _ ≤ K := Finset.sum_le_sum (fun i _ => hk i)
    omega
  let d := K-(r+1)
  let π₂ := 2*Real.pi^2
  let x := primitiveSaddleX g n
  have hRoot : n-(K-(r+1)) = n-K+r+1 := by omega
  have hD : n-1-d = n-K+r := by dsimp only [d]; omega
  have hP : π₂ ≠ 0 := by dsimp only [π₂]; positivity
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hx : x ≠ 0 := (general_planar_saddle_mem g n (by omega) hN).1.ne'
  have hV := (diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable; omega)).ne'
  have hC : realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) ≠ 0 := by
    rw [marked_one_realCoeff_volume, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact div_ne_zero hV (by positivity)
  have hNpow : (n : ℝ)^K = (n : ℝ)^d*(n : ℝ)^r*(n : ℝ) := by
    rw [show K = d+r+1 by dsimp only [d]; omega, pow_succ, pow_add]
  change (n.descFactorial K : ℝ)/(n : ℝ)^K *
      ((π₂ * (n : ℝ)/x)^d * volumeModel P g (n-(K-(r+1))) / volumeModel P g n) = _
  rw [hRoot]
  calc
    _ =
        ((n.descFactorial K : ℝ) * (volumeModel P g (n-K+r+1) / volumeModel P g n)) *
          ((π₂*(n : ℝ)/x)^d / (n : ℝ)^K) := by ring
    _ = _ := by
      rw [cap_star_root_coefficient P g n K r hg hKr hKn, hNpow]
      unfold denseCapLabelFactor shiftedRatio
      rw [show K - (r + 1) = d from rfl, hD, div_pow, mul_pow]
      dsimp only [π₂, x] at *
      field_simp [hP, hn, hx, hC]
      <;> ring

private theorem capLabelFactor_bounds {n K : ℕ} (r : ℕ) (hn : 1 ≤ n)
    (hKr : r+1 ≤ K) (hKn : K ≤ n) :
    (1-(K : ℝ)/(n : ℝ))^r ≤ denseCapLabelFactor n K r ∧
      denseCapLabelFactor n K r ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpos := pow_pos hn' r
  have hcast : ((n-K : ℕ) : ℝ) = (n : ℝ)-(K:ℝ) := Nat.cast_sub hKn
  have hL : (n-K)^r ≤ (n-K+r).descFactorial r := by
    rw [Nat.descFactorial_eq_prod_range]
    calc
      _ = ∏ _ ∈ Finset.range r, (n-K) := by simp only [Finset.prod_const, Finset.card_range]
      _ ≤ _ := Finset.prod_le_prod' fun i hi => by have := Finset.mem_range.mp hi; omega
  have hL' := (show ((n-K : ℕ) : ℝ)^r ≤ ((n-K+r).descFactorial r : ℝ) by exact_mod_cast hL)
  have hN : n-K+r ≤ n := by omega
  have hU : (n-K+r).descFactorial r ≤ n^r :=
    (Nat.descFactorial_le_pow (n-K+r) r).trans (Nat.pow_le_pow_left hN r)
  unfold denseCapLabelFactor
  constructor
  · have hE : 1-(K : ℝ)/(n : ℝ) = ((n-K : ℕ):ℝ)/(n : ℝ) := by
      rw [hcast]
      field_simp [hn'.ne']
    rw [hE, div_pow]
    exact div_le_div_of_nonneg_right hL' hpos.le
  · exact (div_le_one hpos).mpr (by exact_mod_cast hU)

/-- Uniform P.1 coefficient and ordered-label approximation on the
whole (K=O(1/ε)) window at each fixed rank. -/
theorem dense_cap_star_prefactor_uniform (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (r : ℕ) (C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ g in atTop, ∀ K : ℕ, r+1 ≤ K → K ≤ n g →
      (K : ℝ) ≤ C / denseEpsilon g (n g) →
      |denseCapLabelFactor (n g) K r * shiftedRatio P g (n g) (K-(r+1)) - 1| ≤ δ := by
  let e := fun g : ℕ => denseEpsilon g (n g)
  have hprod : Tendsto (fun g => e g*(n g : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (epsilon_model_center_tendsto n hn)
    filter_upwards [dense_window_data n hn C] with g hg
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (n g) 1) hg.2.2.1.le
  let q := fun g => C/(e g*(n g : ℝ))
  have hq : Tendsto q atTop (𝓝 0) := hprod.const_div_atTop C
  have ht : Tendsto (fun g => (1-q g)^r) atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq).pow r
  have hδ2 : 0 < δ/2 := half_pos hδ
  filter_upwards [dense_window_data n hn C, dense_shifts_uniform P n hn C (δ/2) hδ2,
    hq.eventually_lt_const zero_lt_one, ht.eventually_const_lt (show 1-δ/2 < 1 by linarith)]
    with g hg hshift hqg hfg
  intro K hr hK hKC
  have hn' : 0 < (n g : ℝ) := by exact_mod_cast (by have := hg.2.1; omega : 0 < n g)
  have hKq : (K : ℝ)/(n g : ℝ) ≤ q g := by
    dsimp only [q]
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hKC hn'.le
  have hu : ((K-(r+1) : ℕ) : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast Nat.sub_le K (r+1)
  have hratio := hshift (K-(r+1)) (hu.trans hKC)
  obtain ⟨hL, hU⟩ := capLabelFactor_bounds r (by have := hg.2.1; omega) hr hK
  let A := denseCapLabelFactor (n g) K r
  have hA : 0 ≤ A := by dsimp only [A, denseCapLabelFactor]; positivity
  have hAδ : |A-1| ≤ δ/2 := by
    have hcmp := pow_le_pow_left₀ (sub_nonneg.mpr hqg.le) (sub_le_sub_left hKq 1) r
    exact abs_le.mpr ⟨by linarith [hcmp.trans hL], by linarith⟩
  rw [show A * shiftedRatio P g (n g) (K-(r+1)) - 1 =
      A*(shiftedRatio P g (n g) (K-(r+1))-1) + (A-1) by ring]
  calc
    _ ≤ |A*(shiftedRatio P g (n g) (K-(r+1))-1)|+|A-1| := abs_add_le _ _
    _ ≤ δ/2+δ/2 := by
      rw [abs_mul, abs_of_nonneg hA]
      exact add_le_add ((mul_le_mul_of_nonneg_left hratio hA).trans
        (mul_le_of_le_one_left hδ2.le hU)) hAδ
    _ = δ := by ring

end WP.V5.DenseCapCount
