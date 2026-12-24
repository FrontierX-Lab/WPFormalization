import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.FactorialDefinitions
import Mathlib.Analysis.SpecificLimits.Normed

/-! The four exceptional factorial rows in (R.15). The cases where the
central component contains all available genus retain their exact ratio. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseGeometry

open Finset
open scoped BigOperators

private theorem choose_le_on_half (N t k : ℕ) (ht : t ≤ k) (hk : k ≤ N / 2) :
    N.choose t ≤ N.choose k := by
  induction k with
  | zero =>
    have e : t = 0 := by omega
    subst t
    exact le_rfl
  | succ k ih =>
    by_cases htk : t ≤ k
    · exact (ih htk (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    · have e : t = k + 1 := by omega
      subst t
      exact le_rfl

private theorem choose_le_with_two_sides (a b t : ℕ) (ha : t ≤ a) (hb : t ≤ b) :
    (a + b).choose t ≤ (a + b).choose a := by
  by_cases hab : a ≤ b
  · exact choose_le_on_half (a + b) t a ha (by omega)
  · calc
      _ ≤ (a + b).choose b := choose_le_on_half (a + b) t b hb (by omega)
      _ = _ := by
        simpa using Nat.choose_symm (show a ≤ a + b by omega)

private theorem mul_factorial_pair_le (a b t : ℕ) (ha : t ≤ a) (hb : t ≤ b) :
    (a + b).choose t * a.factorial * b.factorial ≤ (a + b).factorial := by
  calc
    _ ≤ (a + b).choose a * a.factorial * b.factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (choose_le_with_two_sides a b t ha hb))
    _ = _ := by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (n := a + b) (k := a) (by omega)

private theorem consecutive_factorial (H : ℕ) (hH : 2 ≤ H) :
    (H.factorial : ℝ) = (H : ℝ) * (H - 1 : ℝ) * ((H - 2).factorial : ℝ) := by
  have h1 := Nat.mul_factorial_pred (show H ≠ 0 by omega)
  have h2 := Nat.mul_factorial_pred (show H - 1 ≠ 0 by omega)
  have hh : H.factorial = H * (H - 1) * (H - 2).factorial := by
    rw [← h1, ← h2, show H - 1 - 1 = H - 2 by omega, Nat.mul_assoc]
  have hR : (H.factorial : ℝ) = (H : ℝ) * (↑(H - 1 : ℕ) : ℝ) *
      ((H - 2).factorial : ℝ) := by exact_mod_cast hh
  simpa only [Nat.cast_sub (show 1 ≤ H by omega), Nat.cast_one] using hR

private theorem prev_factorial_pair (H a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hH : a + b + 1 = H) :
    (a.factorial : ℝ) * (b.factorial : ℝ) / (H.factorial : ℝ) ≤
      1 / ((H : ℝ) * (H - 1 : ℝ)) := by
  have hAB := mul_factorial_pair_le a b 1 ha hb
  rw [Nat.choose_one_right] at hAB
  have hS : a + b = H - 1 := by omega
  rw [hS] at hAB
  have hF : (H - 1).factorial = (H - 1) * (H - 2).factorial := by
    rw [← Nat.mul_factorial_pred (show H - 1 ≠ 0 by omega), show H - 1 - 1 = H - 2 by omega]
  rw [hF] at hAB
  have hle : a.factorial * b.factorial ≤ (H - 2).factorial := by
    exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using hAB) (by omega)
  have hD : 0 < (H : ℝ) * (H - 1 : ℝ) := by
    have h : (2 : ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by omega)
    exact mul_pos (by linarith : 0 < (H : ℝ)) (by linarith : 0 < (H : ℝ) - 1)
  apply (div_le_div_iff₀ (by positivity) hD).mpr
  rw [consecutive_factorial H (by omega), one_mul, mul_comm _ ((H : ℝ) * (H - 1 : ℝ))]
  apply mul_le_mul_of_nonneg_left _ hD.le
  exact_mod_cast hle

private theorem factorial_pair_interior (H a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hH : a + b = H) :
    (a.factorial : ℝ) * (b.factorial : ℝ) / (H.factorial : ℝ) ≤
      2 / ((H : ℝ) * (H - 1 : ℝ)) := by
  have hAB := mul_factorial_pair_le a b 2 ha hb
  rw [hH] at hAB
  have hTwo : (H.choose 2 : ℝ) * 2 = H * (H - 1 : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := H) (k := 2) (by omega)
    have h' : (H.choose 2 : ℝ) * 2 * ((H - 2).factorial : ℝ) = (H.factorial : ℝ) := by
      norm_num [Nat.factorial] at h ⊢
      exact_mod_cast h
    rw [consecutive_factorial H (by omega)] at h'
    exact mul_right_cancel₀ (by positivity) h'
  have hR : (H.choose 2 : ℝ) *
      ((a.factorial : ℝ) * (b.factorial : ℝ)) ≤ (H.factorial : ℝ) := by
    exact_mod_cast (show H.choose 2 * (a.factorial * b.factorial) ≤ H.factorial by
      simpa only [Nat.mul_assoc] using hAB)
  have hD : 0 < (H : ℝ) * (H - 1 : ℝ) := by
    have h : (2 : ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by omega)
    exact mul_pos (by linarith : 0 < (H : ℝ)) (by linarith : 0 < (H : ℝ) - 1)
  apply (div_le_div_iff₀ (by positivity) hD).mpr
  have h := mul_le_mul_of_nonneg_right hR (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← hTwo]
  linarith only [show (a.factorial : ℝ) * (b.factorial : ℝ) * (↑(H.choose 2) * 2) =
    (↑(H.choose 2) * ((a.factorial : ℝ) * (b.factorial : ℝ))) * 2 by ring, h]

private theorem factorial_pair_two_less (H a b : ℕ) (hH : a + b + 2 = H) :
    (a.factorial : ℝ) * (b.factorial : ℝ) / (H.factorial : ℝ) ≤
      1 / ((H : ℝ) * (H - 1 : ℝ)) := by
  have h : a.factorial * b.factorial ≤ (H - 2).factorial := by
    rw [show H - 2 = a + b by omega]
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have hD : 0 < (H : ℝ) * (H - 1 : ℝ) := by
    have hH' : (2 : ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by omega)
    exact mul_pos (by linarith : 0 < (H : ℝ)) (by linarith : 0 < (H : ℝ) - 1)
  apply (div_le_div_iff₀ (by positivity) hD).mpr
  rw [consecutive_factorial H (by omega), one_mul, mul_comm _ ((H : ℝ) * (H - 1 : ℝ))]
  apply mul_le_mul_of_nonneg_left _ hD.le
  exact_mod_cast h

/-- The exact factorial ratios of the four small-boundary cases in (R.15).
The common bound applies away from the two all-central-genus endpoints. -/
theorem cusp_penalty_small_boundary_factorials (H h : ℕ) (hH : 2 ≤ H) (hh : 1 ≤ h) :
    (2 * h < H → cuspPenaltyFactorialRatio 0 (2 * h + 1) H 1 ≤
      2 / ((H : ℝ) * (H - 1 : ℝ))) ∧
    (2 * h + 2 ≤ H → cuspPenaltyFactorialRatio 1 (2 * h + 1) H 1 ≤
      2 / ((H : ℝ) * (H - 1 : ℝ))) ∧
    (2 * h + 2 ≤ H → cuspPenaltyFactorialRatio 0 (2 * h + 2) H 1 ≤
      2 / ((H : ℝ) * (H - 1 : ℝ))) ∧
    (2 * h + 2 ≤ H → cuspPenaltyFactorialRatio 0 (2 * h + 2) H 2 ≤
      2 / ((H : ℝ) * (H - 1 : ℝ))) ∧
    (2 * h = H →
      cuspPenaltyFactorialRatio 0 (2 * h + 1) H 1 = (H : ℝ)⁻¹ ∧
      cuspPenaltyFactorialRatio 1 (2 * h + 1) H 1 = 1) := by
  have hD : 0 ≤ (H : ℝ) * (H - 1 : ℝ) := by
    have hH' : (2 : ℝ) ≤ H := by exact_mod_cast hH
    exact mul_nonneg (by linarith : 0 ≤ (H : ℝ)) (by linarith : 0 ≤ (H : ℝ) - 1)
  have hRelax : 1 / ((H : ℝ) * (H - 1 : ℝ)) ≤ 2 / ((H : ℝ) * (H - 1 : ℝ)) :=
    div_le_div_of_nonneg_right (by norm_num) hD
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hlt
    simpa only [cuspPenaltyFactorialRatio, Nat.zero_add, Nat.factorial_zero, Nat.cast_one,
      one_mul, show 2 * h + 1 - 2 = 2 * h - 1 by omega,
      show H + 2 - (2 * h + 1) - 1 = H - 2 * h by omega] using
      (prev_factorial_pair H (2 * h - 1) (H - 2 * h) (by omega) (by omega) (by omega)).trans hRelax
  · intro hlt
    simpa only [cuspPenaltyFactorialRatio, Nat.factorial_one, Nat.cast_one, one_mul,
      show 1 + (2 * h + 1) - 2 = 2 * h by omega,
      show H + 2 - (2 * h + 1) - 1 = H - 2 * h by omega] using
      factorial_pair_interior H (2 * h) (H - 2 * h) (by omega) (by omega) (by omega)
  · intro hlt
    simpa only [cuspPenaltyFactorialRatio, Nat.zero_add, Nat.factorial_zero, Nat.cast_one,
      one_mul, Nat.add_sub_cancel, show H + 2 - (2 * h + 2) - 1 = H - 2 * h - 1 by omega] using
      (prev_factorial_pair H (2 * h) (H - 2 * h - 1) (by omega) (by omega) (by omega)).trans hRelax
  · intro hlt
    simpa only [cuspPenaltyFactorialRatio, Nat.zero_add, Nat.factorial_zero, Nat.cast_one,
      one_mul, Nat.add_sub_cancel, show H + 2 - (2 * h + 2) - 2 = H - 2 * h - 2 by omega] using
      (factorial_pair_two_less H (2 * h) (H - 2 * h - 2) (by omega)).trans hRelax
  · intro he
    have hF : (H.factorial : ℝ) = (H : ℝ) * ((H - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (show H ≠ 0 by omega)).symm
    simp only [cuspPenaltyFactorialRatio, Nat.zero_add, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, one_mul, mul_one, show 2 * h + 1 - 2 = H - 1 by omega,
      show 1 + (2 * h + 1) - 2 = H by omega, show H + 2 - (2 * h + 1) - 1 = 0 by omega]
    constructor
    · rw [hF]
      field_simp
    · exact div_self (by positivity)

/-- Absorbing both all-central-genus row endpoints by the original geometric
weight. Here (H=2G) and the exponent is (G-1). -/
theorem cusp_penalty_small_boundary_exception_absorption (G : ℕ) (hG : 1 ≤ G)
    (z : ℝ) (hz : 0 ≤ z) (hz₁ : z ≤ 1 / 4) :
    (2 * (G : ℝ)) ^ 2 * z ^ (G - 1) ≤ 4 := by
  have hGpow : (G : ℝ) ≤ (2 : ℝ) ^ (G - 1) := by
    have h := Nat.succ_le_of_lt (show G - 1 < 2 ^ (G - 1) from Nat.lt_two_pow_self)
    exact_mod_cast (show G ≤ 2 ^ (G - 1) from (show G ≤ G - 1 + 1 by omega).trans h)
  have hp : (4 * z) ^ (G - 1) ≤ 1 := by
    have hz₄ : (4 : ℝ) * z ≤ 1 := by linarith
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * z) hz₄ (G - 1)
  calc
    _ ≤ (2 * (2 : ℝ) ^ (G - 1)) ^ 2 * z ^ (G - 1) := by gcongr
    _ = 4 * (4 * z) ^ (G - 1) := by
      rw [mul_pow (4 : ℝ) z, mul_pow, ← pow_mul, mul_comm (G - 1) 2, pow_mul]
      norm_num
      ring
    _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = _ := by norm_num

private theorem positive_geometric_sum_le {S : Finset ℕ} (hS : 0 ∉ S)
    (z : ℝ) (hz : 0 ≤ z) (hz₁ : z ≤ 1 / 4) :
    (∑ h ∈ S, z ^ h) ≤ 2 * z := by
  have hzlt : z < 1 := by linarith
  have ht := hasSum_geometric_of_lt_one hz hzlt
  have hsum := ht.summable.sum_le_tsum (insert 0 S) (fun h _ => pow_nonneg hz h)
  rw [sum_insert hS, pow_zero, ht.tsum_eq] at hsum
  have hfrac : 1 / (1 - z) ≤ 1 + 2 * z := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - z)).mpr
    nlinarith [mul_nonneg hz (show 0 ≤ 1 - 2 * z by linarith)]
  rw [one_div] at hfrac
  linarith [hsum.trans hfrac]

private theorem weighted_exceptional_row_le (G : ℕ) (hG : 1 ≤ G)
    (z : ℝ) (hz : 0 ≤ z) (hz₁ : z ≤ 1 / 4) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 G) (F : ℕ → ℝ)
    (hInterior : ∀ h ∈ S, h < G → F h ≤ 2 / ((2 * (G : ℝ)) * (2 * (G : ℝ) - 1)))
    (hLast : G ∈ S → F G ≤ 1) :
    (∑ h ∈ S, z ^ h * F h) ≤ 12 * z / (2 * (G : ℝ)) ^ 2 := by
  let H := 2 * (G : ℝ)
  have hH : 2 ≤ H := by
    have h : (1 : ℝ) ≤ G := by exact_mod_cast hG
    dsimp [H]
    linarith
  have hH0 : 0 < H := by linarith
  have hH1 : 0 < H - 1 := by linarith
  have hC : 2 / (H * (H - 1)) ≤ 4 / H ^ 2 := by
    apply (div_le_div_iff₀ (mul_pos hH0 hH1) (sq_pos_of_pos hH0)).2
    nlinarith [mul_nonneg hH0.le (show 0 ≤ H - 2 by linarith)]
  have hzero : 0 ∉ S := by
    intro h
    exact (by decide : ¬ 1 ≤ (0 : ℕ)) (mem_Icc.mp (hS h)).1
  have hsum := positive_geometric_sum_le hzero z hz hz₁
  have hlast : z ^ G ≤ 4 * z / H ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hH0)).2
    have h := mul_le_mul_of_nonneg_right
      (cusp_penalty_small_boundary_exception_absorption G hG z hz hz₁) hz
    rw [show G = (G - 1) + 1 by omega, pow_succ]
    simpa only [H, mul_left_comm, mul_comm, mul_assoc] using h
  have hAdd : (∑ h ∈ S, if h = G then z ^ G else 0) ≤ z ^ G := by
    by_cases h : G ∈ S <;> simp [h, pow_nonneg hz]
  calc
    _ ≤ ∑ h ∈ S, (z ^ h * (4 / H^2) + (if h = G then z ^ G else 0)) := by
      apply sum_le_sum
      intro h hh
      by_cases hEq : h = G
      · subst h
        simp only [ite_true]
        exact (mul_le_mul_of_nonneg_left (hLast hh) (pow_nonneg hz _)).trans
          (by rw [mul_one]; exact le_add_of_nonneg_left (by positivity))
      · have hlt : h < G := lt_of_le_of_ne (mem_Icc.mp (hS hh)).2 hEq
        rw [ite_eq_right hEq, add_zero]
        exact mul_le_mul_of_nonneg_left ((hInterior h hh hlt).trans hC) (pow_nonneg hz _)
    _ = ((∑ h ∈ S, z ^ h) * (4 / H ^ 2)) +
        ∑ h ∈ S, if h = G then z ^ G else 0 := by
      rw [sum_add_distrib, sum_mul]
    _ ≤ (2 * z) * (4 / H ^ 2) + 4 * z / H ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hsum (by positivity)) (hAdd.trans hlast)
    _ = _ := by dsimp [H]; ring

/-- The (O(z/H^2)) finite genus sum for each actual small-boundary row.
The last two include only genera for which the complementary factorial
has a nonnegative argument, which excludes the all-central-genus endpoint. -/
theorem cusp_penalty_small_boundary_weighted_rows (G : ℕ) (hG : 1 ≤ G)
    (z : ℝ) (hz : 0 ≤ z) (hz₁ : z ≤ 1 / 4) :
    let H := 2 * G
    let B := 12 * z / (2 * (G : ℝ)) ^ 2
    (∑ h ∈ Icc 1 G, z ^ h * cuspPenaltyFactorialRatio 0 (2 * h + 1) H 1) ≤ B ∧
    (∑ h ∈ Icc 1 G, z ^ h * cuspPenaltyFactorialRatio 1 (2 * h + 1) H 1) ≤ B ∧
    (∑ h ∈ Icc 1 (G - 1), z ^ h * cuspPenaltyFactorialRatio 0 (2 * h + 2) H 1) ≤ B ∧
    (∑ h ∈ Icc 1 (G - 1), z ^ h * cuspPenaltyFactorialRatio 0 (2 * h + 2) H 2) ≤ B := by
  dsimp only
  have hGℝ : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hrows (h : ℕ) (hh : 1 ≤ h) :=
    cusp_penalty_small_boundary_factorials (2 * G) h (by omega) hh
  have hsub : Icc 1 (G - 1) ⊆ Icc 1 G := fun h hh => by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hh
    exact mem_Icc.mpr ⟨ha, by omega⟩
  refine ⟨?_,?_,?_,?_⟩
  · apply weighted_exceptional_row_le G hG z hz hz₁ _ Subset.rfl
    · intro h hh hlt
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hrows h (mem_Icc.mp hh).1).1 (by omega)
    · intro _
      rw [((hrows G hG).2.2.2.2 rfl).1]
      push_cast
      exact inv_le_one_of_one_le₀ (by linarith)
  · apply weighted_exceptional_row_le G hG z hz hz₁ _ Subset.rfl
    · intro h hh hlt
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hrows h (mem_Icc.mp hh).1).2.1 (by omega)
    · intro _
      rw [((hrows G hG).2.2.2.2 rfl).2]
  · apply weighted_exceptional_row_le G hG z hz hz₁ _ hsub
    · intro h hh hlt
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hrows h (mem_Icc.mp hh).1).2.2.1 (by omega)
    · intro h
      have := (mem_Icc.mp h).2
      omega
  · apply weighted_exceptional_row_le G hG z hz hz₁ _ hsub
    · intro h hh hlt
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (hrows h (mem_Icc.mp hh).1).2.2.2.1 (by omega)
    · intro h
      have := (mem_Icc.mp h).2
      omega

end WP.V5.DenseGeometry
