import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.ScalarWeighted
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.FourRemainderMajorantDefinitions

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialRemainder
open WP.V5.PolynomialCertificate.Completion WP.V5.Task2.HigherOrder.Remaining PowerSeries
open scoped BigOperators

def finiteWeightedPowers (Q : PowerSeries ℝ) (w : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n+1), w k*PowerSeries.coeff n (Q^k))

lemma power_coeff_zero_of_lt (Q : PowerSeries ℝ) (hQ0 : constantCoeff Q=0) (n k : ℕ) (hnk : n<k) :
    PowerSeries.coeff n (Q^k)=0 := by
  apply PowerSeries.coeff_of_lt_order
  exact (show (n : ℕ∞)<k by exact_mod_cast hnk).trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hQ0)

lemma finiteWeightedPowers_positive (Q : PowerSeries ℝ) (w : ℕ → ℝ)
    (hQ : psPositive Q) (hw : ∀ k,0≤w k) : psPositive (finiteWeightedPowers Q w) := by
  intro n
  simp only [finiteWeightedPowers,PowerSeries.coeff_mk]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (psPositive_pow hQ k n)

lemma finiteWeightedPowers_summable (Q : PowerSeries ℝ) (w : ℕ → ℝ) (r : ℝ)
    (hQ : psPositive Q) (hw : ∀ k,0≤w k) (hQ0 : constantCoeff Q=0)
    (hr : 0≤r) (hQs : scalarSummable Q r) (hs : Summable (fun k : ℕ => w k*(scalarMass Q r)^k)) :
    scalarSummable (finiteWeightedPowers Q w) r := by
  have hsumk (k : ℕ) : Summable (fun n : ℕ => w k*(PowerSeries.coeff n (Q^k)*r^n)) :=
    ((scalarSummable_iff _ r).1 (scalarSummable_pow hQs hQ hr k)).mul_left (w k)
  have hmass (k : ℕ) : (∑' n : ℕ, w k*(PowerSeries.coeff n (Q^k)*r^n))=w k*(scalarMass Q r)^k := by
    rw [tsum_mul_left,←scalarMass_eq,scalarMass_pow hQs hQ hr]
  have hdouble : Summable (fun p : ℕ × ℕ => w p.1*(PowerSeries.coeff p.2 (Q^p.1)*r^p.2)) := by
    apply (summable_prod_of_nonneg (fun p => mul_nonneg (hw p.1)
      (mul_nonneg (psPositive_pow hQ p.1 p.2) (pow_nonneg hr p.2)))).2
    refine ⟨hsumk,?_⟩
    simpa only [hmass] using hs
  apply (scalarSummable_iff _ r).2
  have he (n : ℕ) : PowerSeries.coeff n (finiteWeightedPowers Q w)*r^n=
      ∑' k : ℕ, w k*(PowerSeries.coeff n (Q^k)*r^n) := by
    rw [tsum_eq_sum (s := Finset.range (n+1)) (fun k hk => by
      rw [power_coeff_zero_of_lt Q hQ0 n k (by have hk' : ¬k<n+1 := fun h => hk (Finset.mem_range.mpr h); omega),zero_mul,mul_zero])]
    simp only [finiteWeightedPowers,PowerSeries.coeff_mk,Finset.sum_mul,mul_assoc]
  simpa only [he,Prod.swap] using hdouble.prod_symm.prod

lemma loss_position_weight_summable (q : ℝ) (hq0 : 0≤q) (hq1 : q<1) (first offset : ℕ) :
    Summable (fun k : ℕ => (if first≤k then ((2*k+offset : ℕ) : ℝ) else 0)*q^k) := by
  have hq : ‖q‖<1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg hq0] using hq1
  have hlin : Summable (fun k : ℕ => (2*(k : ℝ)+(offset : ℝ))*q^k) := by
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (2 : ℝ)
    have h0 := (summable_geometric_of_lt_one hq0 hq1).mul_left (offset : ℝ)
    simpa only [pow_one,mul_add,add_mul,mul_assoc] using h1.add h0
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (by split_ifs <;> positivity) (pow_nonneg hq0 k)) _ hlin
  intro k
  split_ifs
  · simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,le_refl]
  · simp only [zero_mul]
    exact mul_nonneg (by positivity : 0 ≤ 2*(k : ℝ)+(offset : ℝ)) (pow_nonneg hq0 k)

lemma source_weighted_loss_summable (V : PowerSeries ℝ) (b r : ℝ) (first offset : ℕ)
    (hV : psPositive V) (hb : 0≤b) (hr : 0≤r) (hVs : scalarSummable V r)
    (hsmall : b*r*(scalarMass V r)^2<1) : scalarSummable (weightedLossTail V b first offset) r := by
  let Q := C b*PowerSeries.X*V^2
  let w : ℕ → ℝ := fun k => if first≤k then ((2*k+offset : ℕ) : ℝ) else 0
  have hQ : psPositive Q := psPositive_mul (psPositive_mul (psPositive_C b hb) psPositive_X) (psPositive_pow hV 2)
  have hQs : scalarSummable Q r := scalarSummable_mul
    (scalarSummable_mul (scalarSummable_C b r) (scalarSummable_X r) (psPositive_C b hb) psPositive_X hr)
    (scalarSummable_pow hVs hV hr 2) (psPositive_mul (psPositive_C b hb) psPositive_X) (psPositive_pow hV 2) hr
  have hQm : scalarMass Q r=b*r*(scalarMass V r)^2 := by
    change scalarMass (C b*PowerSeries.X*V^2) r=_
    rw [scalarMass_mul _ _ (psPositive_mul (psPositive_C b hb) psPositive_X) (psPositive_pow hV 2) hr,
      scalarMass_mul (scalarSummable_C b r) (scalarSummable_X r) (psPositive_C b hb) psPositive_X hr,
      scalarMass_C,scalarMass_X,scalarMass_pow hVs hV hr]
    · exact scalarSummable_mul (scalarSummable_C b r) (scalarSummable_X r) (psPositive_C b hb) psPositive_X hr
    · exact scalarSummable_pow hVs hV hr 2
  have he : weightedLossTail V b first offset=finiteWeightedPowers Q w := by
    ext n
    simp only [weightedLossTail,finiteWeightedPowers,PowerSeries.coeff_mk]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [w,Q]
    split_ifs <;> simp
  rw [he]
  apply finiteWeightedPowers_summable Q w r hQ (fun k => by dsimp [w]; split_ifs <;> positivity)
    (by dsimp [Q]; simp) hr hQs
  rw [hQm]
  exact loss_position_weight_summable _ (mul_nonneg (mul_nonneg hb hr) (sq_nonneg _)) hsmall first offset

lemma source_weighted_loss_positive (V : PowerSeries ℝ) (b : ℝ) (first offset : ℕ)
    (hV : psPositive V) (hb : 0≤b) : psPositive (weightedLossTail V b first offset) := by
  intro n
  simp only [weightedLossTail,PowerSeries.coeff_mk]
  apply Finset.sum_nonneg
  intro k _
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (psPositive_pow
      (psPositive_mul (psPositive_mul (psPositive_C b hb) psPositive_X) (psPositive_pow hV 2)) k n)
  · exact le_rfl

end WP.V5.PolynomialRemainder
