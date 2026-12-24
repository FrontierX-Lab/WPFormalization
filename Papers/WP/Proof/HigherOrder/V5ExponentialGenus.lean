import Papers.WP.Proof.HigherOrder.V5ExponentialRatioCore
import Papers.WP.Proof.HigherOrder.V5GevreySeparatingCount
import Papers.WP.Proof.HigherOrder.ComplexGenusMajorant

/-! KdV bounded components in the same actual single-weight hierarchy. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_ratioSeries_single_weight (R : ℂ → ℂ) (z : ℂ) (F : ComplexCanonical.HierarchyJet)
    (p u s n N : ℕ) (S : ℝ) (hr : 1 ≤ 2 * u + s) (hn : n + (2 * u + s) ≤ N) (hS : (N : ℝ) ≤ S)
    (c g : WP.HigherOrder.Series) (hc : ∀ i, 0 ≤ PowerSeries.coeff i c) (hg : ∀ i, 0 ≤ PowerSeries.coeff i g)
    (hcusp : ∀ b ∈ Finset.range (2 * u + s), ∀ i : ℕ, i ≤ n →
      ‖PowerSeries.coeff i (F.cusp (p - s + b))‖ ≤ S ^ i * PowerSeries.coeff i c)
    (hgenus : ∀ b ∈ Finset.range u, ∀ i : ℕ, i ≤ n →
      ‖PowerSeries.coeff i (F.genus (p + 2 * b))‖ ≤ S ^ i * PowerSeries.coeff i g) :
    ‖PowerSeries.coeff (n + (2 * u + s)) (ComplexCanonical.ratioSeries R z F p u s)‖ ≤
      ‖ComplexCanonical.kernelA R z‖ ^ (2 * u + s) * Real.exp (2 * u + s : ℕ) * S ^ n *
        PowerSeries.coeff n (geometricMajorant * (c ^ (2 * u + s) * g ^ u)) := by
  let r := 2 * u + s
  have hone (i : ℕ) : 0 ≤ PowerSeries.coeff i (1 : WP.HigherOrder.Series) := by
    rw [PowerSeries.coeff_one]
    split_ifs <;> norm_num
  have hfone (i : ℕ) (_hi : i ≤ n) : ‖PowerSeries.coeff i (1 : PowerSeries ℂ)‖ ≤
      S ^ i * PowerSeries.coeff i (1 : WP.HigherOrder.Series) := by
    rw [PowerSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs with hi
    · subst i; simp
    · simp
  have hb := actual_ratioCore_child_single_weight F p u s n N S hr hn hS c g 1 1 hc hg hone hcusp hgenus hfone
  have hunit : ComplexCanonical.complexityShift (r : ℂ) (1 : PowerSeries ℂ) = 1 := by
    unfold ComplexCanonical.complexityShift
    simpa only [map_one] using (PowerSeries.subst_C (a := ComplexCanonical.shiftVariable (r : ℂ)) (1 : ℂ))
  have hcore : ‖PowerSeries.coeff n (ComplexCanonical.ratioCoreSeries F p u s)‖ ≤
      Real.exp (r : ℝ) * S ^ n * PowerSeries.coeff n (geometricMajorant * (c ^ r * g ^ u)) := by
    change ‖PowerSeries.coeff n (ComplexCanonical.ratioCoreSeries F p u s *
      ComplexCanonical.complexityShift (r : ℂ) 1)‖ ≤ Real.exp (r : ℝ) * S ^ n *
        PowerSeries.coeff n (geometricMajorant * (c ^ r * g ^ u * 1)) at hb
    simpa only [hunit, mul_one] using hb
  have hser : ComplexCanonical.ratioSeries R z F p u s = PowerSeries.C (ComplexCanonical.kernelA R z ^ r) *
      (PowerSeries.X ^ r * ComplexCanonical.ratioCoreSeries F p u s) := by
    dsimp [ComplexCanonical.ratioSeries, ComplexCanonical.ratioCoreSeries, r]
    rw [mul_pow, ← map_pow]
    ring
  rw [hser, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left hcore (pow_nonneg (norm_nonneg _) _)).trans_eq (by ring)

lemma actual_genus_configuration_single_weight (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (F : ComplexCanonical.HierarchyJet) (N p u s : ℕ) (S T : ℝ) (hp : 2 ≤ p) (hs : s < p - 1)
    (hst : Stable u (s + 2)) (hr : 1 ≤ 2 * u + s) (hrN : 2 * u + s ≤ N)
    (hS : ((p + N : ℕ) : ℝ) ≤ S) (hT : 1 ≤ T)
    (hsmall : ∀ v : ℕ, ∀ d : List ℕ, Stable v d.length → ‖ComplexCanonical.smallW P R z v d‖ ≤
      Real.Gamma (complexity v d.length : ℝ) * T ^ complexity v d.length)
    (c g : WP.HigherOrder.Series) (hc : ∀ i, 0 ≤ PowerSeries.coeff i c) (hg : ∀ i, 0 ≤ PowerSeries.coeff i g)
    (hcusp : ∀ b ∈ Finset.range (2 * u + s), ∀ i : ℕ, i + (2 * u + s) ≤ N →
      ‖PowerSeries.coeff i (F.cusp (p - s + b))‖ ≤ S ^ i * PowerSeries.coeff i c)
    (hgenus : ∀ b ∈ Finset.range u, ∀ i : ℕ, i + (2 * u + s) ≤ N →
      ‖PowerSeries.coeff i (F.genus (p + 2 * b))‖ ≤ S ^ i * PowerSeries.coeff i g) :
    ‖PowerSeries.coeff N (PowerSeries.C ((Nat.choose (p - 2) s : ℂ) *
      ComplexCanonical.smallW P R z u (List.replicate (s + 2) 0)) * ComplexCanonical.ratioSeries R z F p u s)‖ ≤
      (T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1) ^ (2 * u + s) * S ^ N *
        PowerSeries.coeff (N - (2 * u + s)) (geometricMajorant * (c ^ (2 * u + s) * g ^ u)) := by
  let r := 2 * u + s
  have hS0 : 0 ≤ S := (Nat.cast_nonneg (p + N)).trans hS
  have hNS : (N : ℝ) ≤ S :=
    (show (N : ℝ) ≤ ((p + N : ℕ) : ℝ) by exact_mod_cast (show N ≤ p + N by omega)).trans hS
  have hsmall' : ‖ComplexCanonical.smallW P R z u (List.replicate (s + 2) 0)‖ ≤ Real.Gamma (r : ℝ) * T ^ r := by
    have hb := hsmall u (List.replicate (s + 2) 0) (by simpa only [List.length_replicate] using hst)
    have heq : complexity u (List.replicate (s + 2) 0).length = r := by simp only [List.length_replicate]; dsimp [complexity, r]; omega
    simpa only [heq] using hb
  have hcount : (Nat.choose (p - 2) s : ℝ) * ‖ComplexCanonical.smallW P R z u (List.replicate (s + 2) 0)‖ ≤
      S ^ r * T ^ r := by
    have hgamma := kdv_label_gamma_budget p r s hr (by dsimp [r]; omega)
    have hps : (p : ℝ) + r ≤ S := by
      push_cast at hS
      have hrR : (r : ℝ) ≤ N := by exact_mod_cast hrN
      linarith
    calc
      _ ≤ (Nat.choose (p - 2) s : ℝ) * (Real.Gamma (r : ℝ) * T ^ r) :=
        mul_le_mul_of_nonneg_left hsmall' (Nat.cast_nonneg _)
      _ = ((Nat.choose (p - 2) s : ℝ) * Real.Gamma (r : ℝ)) * T ^ r := by ring
      _ ≤ ((p : ℝ) + r) ^ r * T ^ r := mul_le_mul_of_nonneg_right hgamma (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hps _) (by positivity)
  have hb := actual_ratioSeries_single_weight R z F p u s (N - r) N S hr (by dsimp [r]; omega) hNS c g hc hg
    (fun b hb i hi => hcusp b hb i (by dsimp [r] at hi ⊢; omega))
    (fun b hb i hi => hgenus b hb i (by dsimp [r] at hi ⊢; omega))
  rw [Nat.sub_add_cancel hrN] at hb
  rw [PowerSeries.coeff_C_mul, norm_mul, norm_mul, Complex.norm_natCast]
  have hcount0 : 0 ≤ S ^ r * T ^ r := by positivity
  apply (mul_le_mul hcount hb (norm_nonneg _) hcount0).trans_eq
  have heR : Real.exp (r : ℝ) = Real.exp 1 ^ r := by simpa only [mul_one] using Real.exp_nat_mul (1 : ℝ) r
  change S ^ r * T ^ r * (‖ComplexCanonical.kernelA R z‖ ^ r * Real.exp (r : ℝ) * S ^ (N - r) *
    PowerSeries.coeff (N - r) (geometricMajorant * (c ^ r * g ^ u))) =
      (T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1) ^ r * S ^ N *
        PowerSeries.coeff (N - r) (geometricMajorant * (c ^ r * g ^ u))
  rw [heR]
  have hpS : S ^ r * S ^ (N - r) = S ^ N := by rw [← pow_add, Nat.add_sub_of_le hrN]
  calc
    _ = (S ^ r * S ^ (N - r)) * (T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1) ^ r *
        PowerSeries.coeff (N - r) (geometricMajorant * (c ^ r * g ^ u)) := by rw [mul_pow, mul_pow]; ring
    _ = _ := by rw [hpS]; ring

def exponentialGenusMajorant (N : ℕ) (B : ℝ) (c g : WP.HigherOrder.Series) : WP.HigherOrder.Series :=
  ∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
    if 1 ≤ 2 * u + s ∧ 2 * u + s ≤ N then PowerSeries.C (B ^ (2 * u + s)) *
      (PowerSeries.X ^ (2 * u + s) * (geometricMajorant * (c ^ (2 * u + s) * g ^ u))) else 0

lemma exponentialGenusMajorant_coeff (N : ℕ) (B : ℝ) (c g : WP.HigherOrder.Series) :
    PowerSeries.coeff N (exponentialGenusMajorant N B c g) =
      ∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
        if 1 ≤ 2 * u + s ∧ 2 * u + s ≤ N then B ^ (2 * u + s) *
          PowerSeries.coeff (N - (2 * u + s)) (geometricMajorant * (c ^ (2 * u + s) * g ^ u)) else 0 := by
  simp only [exponentialGenusMajorant, map_sum]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs with h
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos h.2]
  · simp

lemma actual_genusSeries_exponential_majorant (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (F : ComplexCanonical.HierarchyJet) (profiles : List ℕ → PowerSeries ℂ) (N p : ℕ)
    (S T σ₁ : ℝ) (hp : 2 ≤ p) (hS : ((p + N : ℕ) : ℝ) ≤ S) (hT : 1 ≤ T)
    (hsmall : ∀ v : ℕ, ∀ d : List ℕ, Stable v d.length → ‖ComplexCanonical.smallW P R z v d‖ ≤
      Real.Gamma (complexity v d.length : ℝ) * T ^ complexity v d.length)
    (e c g : WP.HigherOrder.Series) (he : ∀ i, 0 ≤ PowerSeries.coeff i e)
    (hc : ∀ i, 0 ≤ PowerSeries.coeff i c) (hg : ∀ i, 0 ≤ PowerSeries.coeff i g)
    (hprofile : ‖PowerSeries.coeff N (profiles (1 :: List.replicate (p - 1) 0))‖ ≤
      S ^ N * PowerSeries.coeff N e * Real.exp σ₁)
    (hcusp : ∀ loss q i : ℕ, 1 ≤ loss → loss ≤ N → 1 ≤ q → q ≤ p + loss → i + loss ≤ N →
      ‖PowerSeries.coeff i (F.cusp q)‖ ≤ S ^ i * PowerSeries.coeff i c)
    (hgenus : ∀ loss q i : ℕ, 1 ≤ loss → loss ≤ N → 1 ≤ q → q ≤ p + loss → i + loss ≤ N →
      ‖PowerSeries.coeff i (F.genus q)‖ ≤ S ^ i * PowerSeries.coeff i g) :
    ‖PowerSeries.coeff N (ComplexCanonical.genusSeries P R z F profiles N p)‖ ≤
      S ^ N * PowerSeries.coeff N (PowerSeries.C (Real.exp σ₁) * e + PowerSeries.C 3 *
        exponentialGenusMajorant N (T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1) c g) := by
  let B := T * ‖ComplexCanonical.kernelA R z‖ * Real.exp 1
  let f := fun u s => if 1 ≤ 2 * u + s ∧ 2 * u + s ≤ N then B ^ (2 * u + s) *
    PowerSeries.coeff (N - (2 * u + s)) (geometricMajorant * (c ^ (2 * u + s) * g ^ u)) else 0
  let H : PowerSeries ℂ := ∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (p - 1),
    if Stable u (s + 2) ∧ 1 ≤ 2 * u + s ∧ 2 * u + s ≤ N then
      PowerSeries.C ((Nat.choose (p - 2) s : ℂ) * ComplexCanonical.smallW P R z u (List.replicate (s + 2) 0)) *
        ComplexCanonical.ratioSeries R z F p u s else 0
  have hS0 : 0 ≤ S := (Nat.cast_nonneg (p + N)).trans hS
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hf (u s : ℕ) : 0 ≤ f u s := by
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (pow_nonneg hB _)
        (coeff_mul_nonneg geometricMajorant_coeff_nonneg
          (coeff_mul_nonneg (coeff_pow_nonneg hc _) (coeff_pow_nonneg hg _)) _)
    · exact le_rfl
  have hterm (u s : ℕ) (hs : s < p - 1) :
      ‖PowerSeries.coeff N (if Stable u (s + 2) ∧ 1 ≤ 2 * u + s ∧ 2 * u + s ≤ N then
        PowerSeries.C ((Nat.choose (p - 2) s : ℂ) * ComplexCanonical.smallW P R z u (List.replicate (s + 2) 0)) *
          ComplexCanonical.ratioSeries R z F p u s else 0)‖ ≤ S ^ N * f u s := by
    by_cases ht : Stable u (s + 2) ∧ 1 ≤ 2 * u + s ∧ 2 * u + s ≤ N
    · rw [if_pos ht]
      have hb := actual_genus_configuration_single_weight P R z F N p u s S T hp hs ht.1 ht.2.1 ht.2.2 hS hT hsmall c g hc hg
        (by
          intro b hb i hi
          have hbr := Finset.mem_range.mp hb
          exact hcusp (2 * u + s) (p - s + b) i ht.2.1 ht.2.2 (by omega) (by omega) hi)
        (by
          intro b hb i hi
          have hbu := Finset.mem_range.mp hb
          exact hgenus (2 * u + s) (p + 2 * b) i ht.2.1 ht.2.2 (by omega) (by omega) hi)
      dsimp only [f]
      rw [if_pos ht.2]
      simpa only [B, mul_assoc, mul_comm, mul_left_comm] using hb
    · rw [if_neg ht, map_zero, norm_zero]
      exact mul_nonneg (pow_nonneg hS0 _) (hf u s)
  have hH : ‖PowerSeries.coeff N H‖ ≤ S ^ N * PowerSeries.coeff N (exponentialGenusMajorant N B c g) := by
    simp only [H, map_sum]
    calc
      _ ≤ ∑ u ∈ Finset.range (N + 1), ‖∑ s ∈ Finset.range (p - 1), PowerSeries.coeff N
          (if Stable u (s + 2) ∧ 1 ≤ 2 * u + s ∧ 2 * u + s ≤ N then
            PowerSeries.C ((Nat.choose (p - 2) s : ℂ) * ComplexCanonical.smallW P R z u (List.replicate (s + 2) 0)) *
              ComplexCanonical.ratioSeries R z F p u s else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (p - 1), ‖PowerSeries.coeff N
          (if Stable u (s + 2) ∧ 1 ≤ 2 * u + s ∧ 2 * u + s ≤ N then
            PowerSeries.C ((Nat.choose (p - 2) s : ℂ) * ComplexCanonical.smallW P R z u (List.replicate (s + 2) 0)) *
              ComplexCanonical.ratioSeries R z F p u s else 0)‖ := Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (p - 1), S ^ N * f u s :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun s hs => hterm u s (Finset.mem_range.mp hs)))
      _ = S ^ N * (∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (p - 1), f u s) := by simp only [Finset.mul_sum]
      _ ≤ S ^ N * (∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1), f u s) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ =>
          ComplexCanonical.sum_range_le_of_zero_above N (p - 1) (f u) (hf u) (by
            intro s hs
            dsimp only [f]
            rw [if_neg (by omega)]))) (pow_nonneg hS0 _)
      _ = _ := by rw [exponentialGenusMajorant_coeff]
  change ‖PowerSeries.coeff N (profiles (1 :: List.replicate (p - 1) 0) - PowerSeries.C 3 * H)‖ ≤ _
  rw [map_sub, PowerSeries.coeff_C_mul]
  calc
    _ ≤ ‖PowerSeries.coeff N (profiles (1 :: List.replicate (p - 1) 0))‖ + 3 * ‖PowerSeries.coeff N H‖ := by
      simpa only [norm_mul, Complex.norm_ofNat] using norm_sub_le
        (PowerSeries.coeff N (profiles (1 :: List.replicate (p - 1) 0))) ((3 : ℂ) * PowerSeries.coeff N H)
    _ ≤ S ^ N * PowerSeries.coeff N e * Real.exp σ₁ + 3 * (S ^ N * PowerSeries.coeff N (exponentialGenusMajorant N B c g)) :=
      add_le_add hprofile (mul_le_mul_of_nonneg_left hH (by norm_num))
    _ = _ := by rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]; ring

#print axioms actual_ratioSeries_single_weight
#print axioms actual_genus_configuration_single_weight
#print axioms actual_genusSeries_exponential_majorant

end WP.HigherOrder.V5
