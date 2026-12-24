import Papers.WP.Proof.HigherOrder.V5GevreyMajorantBudgets
import Papers.WP.Proof.HigherOrder.V5ExponentialSeparating
import Papers.WP.Proof.HigherOrder.V5ExponentialGenus
import Papers.WP.Proof.HigherOrder.FiniteLossDomination

/-! The finite loss sums produced by the actual operators are absorbed by the
new v5 resolvent, using unit constant terms instead of an extra order factorial. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma unit_loss_power_product_bound (c g : WP.HigherOrder.Series)
    (hc : ∀ i, 0 ≤ PowerSeries.coeff i c) (hg : ∀ i, 0 ≤ PowerSeries.coeff i g)
    (hc0 : PowerSeries.coeff 0 c = 1) (hg0 : PowerSeries.coeff 0 g = 1)
    (u s n : ℕ) :
    PowerSeries.coeff n (c ^ (2 * u + s) * g ^ u) ≤
      PowerSeries.coeff n ((c ^ 2 * g ^ 2) ^ (2 * u + s)) := by
  have hb := coeff_mul_mono (coeff_pow_nonneg hc (2 * u + s)) (coeff_pow_nonneg hg u)
    (fun k => unit_power_coeff_mono c hc hc0 (2 * u + s) (2 * (2 * u + s)) k (by omega))
    (fun k => unit_power_coeff_mono g hg hg0 u (2 * (2 * u + s)) k (by omega)) n
  simpa only [mul_pow, ← pow_mul] using hb

lemma unit_finite_loss_coeff_le_power_tail (L N : ℕ) (B b : ℝ) (hB : 0 ≤ B) (hb : 2 * B ≤ b)
    (c g e E : WP.HigherOrder.Series)
    (hc : ∀ i, 0 ≤ PowerSeries.coeff i c) (hg : ∀ i, 0 ≤ PowerSeries.coeff i g)
    (he : ∀ i, 0 ≤ PowerSeries.coeff i e)
    (hc0 : PowerSeries.coeff 0 c = 1) (hg0 : PowerSeries.coeff 0 g = 1)
    (heE : ∀ i, PowerSeries.coeff i e ≤ PowerSeries.coeff i E) :
    PowerSeries.coeff N (finiteLossSeries L N B c g e) ≤
      PowerSeries.coeff N (E * (∑ r ∈ Finset.range (N + 1), if L ≤ r then
        (PowerSeries.C b * PowerSeries.X * (c ^ 2 * g ^ 2)) ^ r else 0)) := by
  have hE : ∀ i, 0 ≤ PowerSeries.coeff i E := fun i => (he i).trans (heE i)
  let H := c ^ 2 * g ^ 2
  have hH : ∀ i, 0 ≤ PowerSeries.coeff i H := coeff_mul_nonneg (coeff_pow_nonneg hc 2) (coeff_pow_nonneg hg 2)
  let f : ℕ → ℝ := fun r => B ^ r * PowerSeries.coeff (N - r) (H ^ r * E)
  have hf (r : ℕ) : 0 ≤ f r := mul_nonneg (pow_nonneg hB _) (coeff_mul_nonneg (coeff_pow_nonneg hH _) hE _)
  have hpoint (u s : ℕ) : B ^ (2 * u + s) * PowerSeries.coeff (N - (2 * u + s)) (c ^ (2 * u + s) * g ^ u * e) ≤ f (2 * u + s) := by
    have hm := coeff_mul_mono (coeff_mul_nonneg (coeff_pow_nonneg hc _) (coeff_pow_nonneg hg _)) he
      (unit_loss_power_product_bound c g hc hg hc0 hg0 u s) heE (N - (2 * u + s))
    exact mul_le_mul_of_nonneg_left hm (pow_nonneg hB _)
  rw [finiteLossSeries_coeff]
  calc
    _ ≤ ∑ u ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
        if L ≤ 2 * u + s ∧ 2 * u + s ≤ N then f (2 * u + s) else 0 := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro s hs
      split_ifs
      · exact hpoint u s
      · exact le_rfl
    _ ≤ ∑ r ∈ Finset.range (N + 1), if L ≤ r then (2 : ℝ) ^ r * f r else 0 :=
      loss_pair_count_bound L N f hf
    _ ≤ _ := by
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_le_sum
      intro r hr
      by_cases hL : L ≤ r
      · rw [if_pos hL, if_pos hL]
        have hrN : r ≤ N := by have := Finset.mem_range.mp hr; omega
        have hser : E * (PowerSeries.C b * PowerSeries.X * H) ^ r =
            PowerSeries.C (b ^ r) * (PowerSeries.X ^ r * (H ^ r * E)) := by
          rw [mul_pow, mul_pow, ← map_pow]
          ring
        change (2 : ℝ) ^ r * f r ≤ PowerSeries.coeff N (E * (PowerSeries.C b * PowerSeries.X * H) ^ r)
        rw [hser, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos hrN]
        have hb' := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * B) hb r
        have hm := mul_le_mul_of_nonneg_right hb' (coeff_mul_nonneg (coeff_pow_nonneg hH r) hE (N - r))
        simpa only [f, mul_pow, mul_assoc] using hm
      · simp only [if_neg hL, mul_zero, map_zero, le_refl]

lemma exponentialSeparatingMajorant_eq_finiteLoss (N : ℕ) (B : ℝ) (e c g : WP.HigherOrder.Series) :
    exponentialSeparatingMajorant N B e c g = finiteLossSeries 2 N B c g (geometricMajorant * e) := by
  unfold exponentialSeparatingMajorant finiteLossSeries
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> ring

lemma exponentialGenusMajorant_eq_finiteLoss (N : ℕ) (B : ℝ) (c g : WP.HigherOrder.Series) :
    exponentialGenusMajorant N B c g = finiteLossSeries 1 N B c g geometricMajorant := by
  unfold exponentialGenusMajorant finiteLossSeries
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs <;> ring

lemma gevrey_loss_argument_nonnegative (b : ℕ) (U : Fin 7 → WP.HigherOrder.Series)
    (hU : ∀ i j, 0 ≤ PowerSeries.coeff j (U i)) :
    ∀ n, 0 ≤ PowerSeries.coeff n (gevreySolutionLossArgument b U) := by
  have hc := gevreySolutionUnit_nonnegative U hU 3
  have hg := gevreySolutionUnit_nonnegative U hU 6
  have hb := coefficient_nonnegative_C_X_mul (b : ℝ) (Nat.cast_nonneg b)
    (gevreySolutionUnit U 3 ^ 2 * gevreySolutionUnit U 6 ^ 2)
      (coeff_mul_nonneg (coeff_pow_nonneg hc 2) (coeff_pow_nonneg hg 2))
  simpa only [gevreySolutionLossArgument, mul_assoc] using hb

lemma gevrey_loss_tail_equation (b : ℕ) (U : Fin 7 → WP.HigherOrder.Series)
    (h0 : zeroConstant U) (hfixed : formalFixedPoint (gevreyMajorantSystem b) U) :
    let L := gevreySolutionLossArgument b U
    let V := gevreySolutionUnit U 1
    L ^ 2 * V = L ^ 2 + L * (L ^ 2 * V) ∧ L + L ^ 2 * V = L * V := by
  have hV := (gevreyMajorant_fixed_equations b U h0 hfixed).2.1
  constructor
  · linear_combination (gevreySolutionLossArgument b U) ^ 2 * hV
  · linear_combination -(gevreySolutionLossArgument b U) * hV

lemma gevrey_separating_loss_domination (b : ℕ) (hb1 : 1 ≤ b) (U : Fin 7 → WP.HigherOrder.Series)
    (h0 : zeroConstant U) (hfixed : formalFixedPoint (gevreyMajorantSystem b) U)
    (hU : ∀ i j, 0 ≤ PowerSeries.coeff j (U i)) (B : ℝ) (hB : 0 ≤ B) (hb : 2 * B ≤ (b : ℝ)) (N : ℕ) :
    PowerSeries.coeff N (exponentialSeparatingMajorant N B (gevreySolutionUnit U 2)
      (gevreySolutionUnit U 3) (gevreySolutionUnit U 6)) ≤
      PowerSeries.coeff N ((gevreySolutionUnit U 0 * gevreySolutionUnit U 2) *
        (gevreySolutionLossArgument b U ^ 2 * gevreySolutionUnit U 1)) := by
  let Q := gevreySolutionUnit U 0
  let E := gevreySolutionUnit U 2
  let C := gevreySolutionUnit U 3
  let G := gevreySolutionUnit U 6
  let L := gevreySolutionLossArgument b U
  let Z := L ^ 2 * gevreySolutionUnit U 1
  have hQ := gevreySolutionUnit_nonnegative U hU 0
  have hE := gevreySolutionUnit_nonnegative U hU 2
  have hC := gevreySolutionUnit_nonnegative U hU 3
  have hG := gevreySolutionUnit_nonnegative U hU 6
  have hL := gevrey_loss_argument_nonnegative b U hU
  have hZ := coeff_mul_nonneg (coeff_pow_nonneg hL 2) (gevreySolutionUnit_nonnegative U hU 1)
  have hZE : Z = L ^ 2 + L * Z := (gevrey_loss_tail_equation b U h0 hfixed).1
  have hcompare := coeff_mul_mono geometricMajorant_coeff_nonneg hE
    (gevrey_geom_le_Q b hb1 U h0 hfixed) (fun _ => le_rfl)
  have hi := unit_finite_loss_coeff_le_power_tail 2 N B (b : ℝ) hB hb C G
    (geometricMajorant * E) (Q * E) hC hG (coeff_mul_nonneg geometricMajorant_coeff_nonneg hE)
    (gevreySolutionUnit_coeff_zero U h0 3) (gevreySolutionUnit_coeff_zero U h0 6) hcompare
  have hLeq : PowerSeries.C (b : ℝ) * PowerSeries.X * (C ^ 2 * G ^ 2) = L := by dsimp [L, C, G, gevreySolutionLossArgument]; ring
  rw [hLeq] at hi
  rw [exponentialSeparatingMajorant_eq_finiteLoss]
  exact hi.trans (lossPartial_mul_coeff_le L Z (Q * E) hL hZ hZE (coeff_mul_nonneg hQ hE) N N)

lemma gevrey_genus_loss_domination (b : ℕ) (hb1 : 1 ≤ b) (U : Fin 7 → WP.HigherOrder.Series)
    (h0 : zeroConstant U) (hfixed : formalFixedPoint (gevreyMajorantSystem b) U)
    (hU : ∀ i j, 0 ≤ PowerSeries.coeff j (U i)) (B : ℝ) (hB : 0 ≤ B) (hb : 2 * B ≤ (b : ℝ)) (N : ℕ) :
    PowerSeries.coeff N (exponentialGenusMajorant N B (gevreySolutionUnit U 3) (gevreySolutionUnit U 6)) ≤
      PowerSeries.coeff N (gevreySolutionUnit U 0 * gevreySolutionLossArgument b U * gevreySolutionUnit U 1) := by
  let Q := gevreySolutionUnit U 0
  let C := gevreySolutionUnit U 3
  let G := gevreySolutionUnit U 6
  let L := gevreySolutionLossArgument b U
  let Z := L ^ 2 * gevreySolutionUnit U 1
  have hQ := gevreySolutionUnit_nonnegative U hU 0
  have hC := gevreySolutionUnit_nonnegative U hU 3
  have hG := gevreySolutionUnit_nonnegative U hU 6
  have hL := gevrey_loss_argument_nonnegative b U hU
  have hZ := coeff_mul_nonneg (coeff_pow_nonneg hL 2) (gevreySolutionUnit_nonnegative U hU 1)
  have hZE : Z = L ^ 2 + L * Z := (gevrey_loss_tail_equation b U h0 hfixed).1
  have hi := unit_finite_loss_coeff_le_power_tail 1 N B (b : ℝ) hB hb C G geometricMajorant Q
    hC hG geometricMajorant_coeff_nonneg (gevreySolutionUnit_coeff_zero U h0 3)
    (gevreySolutionUnit_coeff_zero U h0 6) (gevrey_geom_le_Q b hb1 U h0 hfixed)
  have hLeq : PowerSeries.C (b : ℝ) * PowerSeries.X * (C ^ 2 * G ^ 2) = L := by dsimp [L, C, G, gevreySolutionLossArgument]; ring
  rw [hLeq] at hi
  have htail : ∀ n, 0 ≤ PowerSeries.coeff n (∑ r ∈ Finset.range (N + 1), if 1 ≤ r then L ^ r else 0) := by
    intro n
    rw [map_sum]
    exact Finset.sum_nonneg (fun r hr => by split_ifs; exact coeff_pow_nonneg hL r n; simp)
  have hh := coeff_mul_mono hQ htail (fun _ => le_rfl) (lossPowerTail_one_coeff_le L Z hL hZ hZE N) N
  rw [exponentialGenusMajorant_eq_finiteLoss]
  apply (hi.trans hh).trans_eq
  have hLV : L + Z = L * gevreySolutionUnit U 1 := (gevrey_loss_tail_equation b U h0 hfixed).2
  rw [hLV, mul_assoc]

#print axioms unit_finite_loss_coeff_le_power_tail
#print axioms gevrey_separating_loss_domination
#print axioms gevrey_genus_loss_domination

end WP.HigherOrder.V5
