import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.PathSumDefinitions
import Papers.WP.Proof.HigherOrder.V5JointShiftMajorant
import Papers.WP.Proof.HigherOrder.V5SingleWeightShift

noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma allocated_linear_shift_coefficient_bound (role : LinearAllocation) (j k q : ℕ)
    (hj : 1 ≤ j) (horder : scalarOrder role+k+q = j-1) :
    ‖linearShiftCoefficient role k q‖ ≤ (j:ℝ)^q/(q.factorial:ℝ) := by
  have hs : shiftedScalarOrder role ≤ scalarOrder role := by
    cases role <;> simp only [shiftedScalarOrder,scalarOrder] <;> omega
  let e : ℕ := 1+shiftedScalarOrder role+k
  have he : 1 ≤ e := by dsimp [e];omega
  have heq : e+q-1 ≤ j := by dsimp [e];omega
  have hb := complex_inverse_linear_pow_norm_le_real (1:ℂ) 1 (by norm_num) e q
  simp only [map_one,one_mul] at hb
  have hr := inverse_linear_pow_coeff 1 e q he
  simp only [map_one,one_mul,one_pow,mul_one] at hr
  rw [hr] at hb
  change ‖linearShiftCoefficient role k q‖ ≤ _ at hb
  apply hb.trans
  apply (Nat.choose_le_pow_div q (e+q-1)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  exact_mod_cast heq

lemma allocated_linear_shift_weight_bound (role : LinearAllocation) (j k q M p : ℕ)
    (hj : 1 ≤ j) (horder : scalarOrder role+k+q = j-1) (hM : 2 ≤ M)
    (a : ℝ) (ha : 0 < a) :
    ‖linearShiftCoefficient role k q‖ ≤
      (a/(M:ℝ))^q*pathWeight M p j a^q/(q.factorial:ℝ) := by
  have hMp : (0:ℝ) < M := by exact_mod_cast (show 0<M by omega)
  have hbase : (j:ℝ) ≤ (a/(M:ℝ))*pathWeight M p j a := by
    unfold pathWeight
    have he : (a/(M:ℝ))*((p:ℝ)+(M:ℝ)*j/a) = a*(p:ℝ)/(M:ℝ)+j := by field_simp
    rw [he]
    linarith [div_nonneg (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) p)) hMp.le]
  apply (allocated_linear_shift_coefficient_bound role j k q hj horder).trans
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg j) hbase q
  rw [mul_pow] at hp
  exact div_le_div_of_nonneg_right hp (by positivity)

end WP.HigherOrder.V5
