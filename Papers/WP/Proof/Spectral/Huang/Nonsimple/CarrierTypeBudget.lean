import Papers.WP.Proof.Spectral.Huang.UniformKernel.UniformKernelOrders
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open Real

lemma carrier_type_card_bound (T:ℝ) : Fintype.card (HuangCarrierTypes T) ≤ (⌊2*T/Real.pi⌋₊+3)^3 := by
  apply (Fintype.card_subtype_le _).trans
  simp only [Fintype.card_prod,Fintype.card_fin]
  nlinarith

lemma carrier_support_floor_le_order (R:ℕ)(T:ℝ)(hT:0 ≤ T) : ⌊2*T/Real.pi⌋₊ ≤ huangOrder R T := by
  have hf := Nat.floor_le (show 0 ≤ 2*T/Real.pi by positivity)
  have hratio:2*T/Real.pi ≤ T := (div_le_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_gt_three])
  have hc:((⌊2*T/Real.pi⌋₊:ℕ):ℝ) ≤ ⌈T⌉₊ := (hf.trans hratio).trans (Nat.le_ceil T)
  have hcNat:⌊2*T/Real.pi⌋₊ ≤ ⌈T⌉₊ := by exact_mod_cast hc
  unfold huangOrder
  omega

lemma carrier_type_scalar_budget (c C ρ M:ℕ)(hc:1 ≤ c)(hC:c+8 ≤ C)(hρ:1 ≤ ρ)(hM:M ≤ ρ) :
    ((M+3:ℕ):ℝ)^3*((c*ρ:ℕ):ℝ)^(c*ρ) ≤ ((C*ρ:ℕ):ℝ)^(C*ρ) := by
  have hbase:((c*ρ:ℕ):ℝ) ≤ ((C*ρ:ℕ):ℝ) := by exact_mod_cast (show c*ρ ≤ C*ρ by nlinarith)
  have hMbase:((M+3:ℕ):ℝ) ≤ ((C*ρ:ℕ):ℝ) := by exact_mod_cast (show M+3 ≤ C*ρ by nlinarith)
  have hbig:(1:ℝ) ≤ ((C*ρ:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ C*ρ by nlinarith)
  calc
    _ ≤ ((C*ρ:ℕ):ℝ)^3*((C*ρ:ℕ):ℝ)^(c*ρ) := mul_le_mul
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hMbase _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _)
        (by positivity) (by positivity)
    _ = ((C*ρ:ℕ):ℝ)^(3+c*ρ) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hbig (by nlinarith)

end WP.V5.Spectral.RetainedProof
