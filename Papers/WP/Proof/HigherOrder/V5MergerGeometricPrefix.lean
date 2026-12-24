import Papers.WP.Proof.HigherOrder.V5MergerAtomRemainder

/-! The actual merger atom retains exactly one profile degree factor and a
strict lower-order convolution, with genuine known finite coefficients. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma finite_power_prefix_bound (b B : ℝ) (hb : 0 ≤ b) (hB : 2 ≤ B) (hbB : b ≤ B) (n : ℕ) :
    (∑ i ∈ Finset.range n, b ^ i) ≤ B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hp := pow_le_pow_left₀ hb hbB n
    nlinarith [pow_nonneg (by linarith : 0 ≤ B) n]

lemma actual_merger_atom_geometric_prefix (P : PsiTheory) (g p L : ℕ)
    (hg : 2 ≤ g) (hp : 2 ≤ p) (hL : 2 ≤ L) (d : List ℕ) (hd : d.length = p - 1)
    (S κ C B Edeg : ℝ) (hS : (L : ℝ) ≤ S) (hκ : (L : ℝ) / (complexity g p : ℝ) ≤ κ)
    (hC : 0 < C) (hB : 0 < B) (hEdeg : 1 ≤ Edeg)
    (Y : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀) (Cq : ℝ) (hCq : 0 ≤ Cq)
    (E : ℕ → ℝ) (hE : ∀ i, 0 ≤ E i)
    (hCusp : |cuspCorrection P g (p - 1) Y - truncationValue (formalCusp P Y (p - 1)) (L - 1)
        (1 / ((complexity g p : ℝ) - 1))| ≤ Cq * S ^ (L - 1) / ((complexity g p : ℝ) - 1) ^ (L - 1))
    (hProfile : ∀ j : ℕ, 1 ≤ j → j ≤ L - 1 → |profile P g d Y - truncationValue (formalProfile P Y d) j
        (1 / ((complexity g p : ℝ) - 1))| ≤ (E j * Edeg) * S ^ j / ((complexity g p : ℝ) - 1) ^ j)
    (hcoeffC : ∀ i : ℕ, i ≤ L - 1 → |PowerSeries.coeff i (formalCusp P Y (p - 1))| ≤ C * B ^ i * S ^ i)
    (hcoeffP : ∀ i : ℕ, i ≤ L - 1 → |PowerSeries.coeff i (formalProfile P Y d)| ≤ C * B ^ i * S ^ i * Edeg) :
    let B' := 2 * max (2 * max B 1) 1
    |(W P g (p - 1) Y / W P g p Y) * profile P g d Y -
      truncationValue (PowerSeries.C (A Y) * complexityShift 1
        (PowerSeries.X * (formalCusp P Y (p - 1) * formalProfile P Y d))) L (1 / (complexity g p : ℝ))| ≤
      |A Y| * Real.exp (2 * κ + 1) * (1 + C + 2 * C ^ 2) * S ^ (L - 1) / (complexity g p : ℝ) ^ L * Edeg *
        (Cq + (∑ i ∈ Finset.range (L - 1), B' ^ i * E (L - 1 - i)) + B' ^ L) := by
  let Bp := 2 * max B 1
  let B' := 2 * max Bp 1
  have hBp : 0 ≤ Bp := by dsimp [Bp]; positivity
  have hB'2 : 2 ≤ B' := by dsimp [B']; linarith [le_max_right Bp 1]
  have hBBp : B ≤ Bp := by dsimp [Bp]; linarith [le_max_left B 1, le_max_right B 1]
  have hBpB' : Bp ≤ B' := by dsimp [B']; linarith [le_max_left Bp 1, le_max_right Bp 1]
  have hBB' : B ≤ B' := hBBp.trans hBpB'
  have hS0 : 0 ≤ S := (Nat.cast_nonneg L).trans hS
  have hE0 : 0 < Edeg := by linarith
  have hprod (i : ℕ) (hi : i < L - 1) :
      |PowerSeries.coeff i (formalCusp P Y (p - 1) * formalProfile P Y d)| ≤
        ((2 * C ^ 2) * Bp ^ i * Edeg) * S ^ i := by
    have hh := product_coeff_single_weight_degree_bound _ _ i C B S Edeg hC.le hB.le hS0 hE0
      (fun j hj => hcoeffC j (hj.trans hi.le)) (fun j hj => hcoeffP j (hj.trans hi.le))
    exact hh.trans_eq (by dsimp [Bp]; ring)
  have hb := actual_merger_atom_single_weight P g p L hg hp hL d hd S κ hS hκ Y hY Cq hCq
    (fun i => C * B ^ i) (fun i => (2 * C ^ 2) * Bp ^ i * Edeg) (fun i => E i * Edeg)
    (by intro i; positivity) (by intro i; positivity) (fun i => mul_nonneg (hE i) hE0.le)
    hCusp hProfile (fun i hi => hcoeffC i hi.le) hprod
  let V := ∑ i ∈ Finset.range (L - 1), B' ^ i * E (L - 1 - i)
  have hV : 0 ≤ V := Finset.sum_nonneg (fun i hi => mul_nonneg (pow_nonneg (by linarith) _) (hE _))
  have hconv : (∑ i ∈ Finset.range (L - 1), (C * B ^ i) * (E (L - 1 - i) * Edeg)) ≤ C * Edeg * V := by
    dsimp only [V]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le hBB' i) (hE (L - 1 - i))
    convert mul_le_mul_of_nonneg_left hh (mul_nonneg hC.le hE0.le) using 1 <;> ring
  have hforce : (∑ i ∈ Finset.range (L - 1), (2 * C ^ 2) * Bp ^ i * Edeg) ≤ 2 * C ^ 2 * Edeg * B' ^ L := by
    have hh := (finite_power_prefix_bound Bp B' hBp hB'2 hBpB' (L - 1)).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ B') (show L - 1 ≤ L by omega))
    have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * C ^ 2 * Edeg)
    convert hm using 1 <;> simp only [Finset.mul_sum] <;> ring
  have hCq' : Cq ≤ Edeg * Cq := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hEdeg hCq
  have hbracket : Cq + (∑ i ∈ Finset.range (L - 1), (C * B ^ i) * (E (L - 1 - i) * Edeg)) +
      (∑ i ∈ Finset.range (L - 1), (2 * C ^ 2) * Bp ^ i * Edeg) ≤
      Edeg * (1 + C + 2 * C ^ 2) * (Cq + V + B' ^ L) := by
    have h1 : 1 ≤ 1 + C + 2 * C ^ 2 := by nlinarith [sq_nonneg C]
    have h2 : C ≤ 1 + C + 2 * C ^ 2 := by nlinarith [sq_nonneg C]
    have h3 : 2 * C ^ 2 ≤ 1 + C + 2 * C ^ 2 := by linarith
    have hh1 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hE0.le hCq)
    have hh2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hE0.le hV)
    have hh3 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hE0.le (pow_nonneg (by linarith : 0 ≤ B') L))
    nlinarith only [hCq', hconv, hforce, hh1, hh2, hh3]
  exact hb.trans ((mul_le_mul_of_nonneg_left hbracket (by positivity)).trans_eq (by ring))

#print axioms finite_power_prefix_bound
#print axioms actual_merger_atom_geometric_prefix
end WP.HigherOrder.V5
