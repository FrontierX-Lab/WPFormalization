import Papers.WP.Proof.Spectral.Huang.Nonsimple.NonsimpleOrbitalExpansion
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalRecordDomain
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalTailExtension

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral
open WP.External Real Finset Filter
open scoped Topology

lemma huang_carrier_support_order (R h a k : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (_hk : 1 ≤ k) (hs : WP.Stable h (a + k))
    (hm : carrierComplexity h a k ≤ ⌊2 * T / Real.pi⌋₊) :
    carrierOrder h a k R ≤ huangOrder R T ∧ k ≤ 2 * huangOrder R T := by
  have hf : (⌊2 * T / Real.pi⌋₊ : ℝ) ≤ 2 * T / Real.pi := Nat.floor_le (by positivity)
  have hp : 2 * T / Real.pi ≤ T := (div_le_iff₀ Real.pi_pos).mpr
    (by nlinarith [Real.two_le_pi])
  have hc : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have hi : ⌊2 * T / Real.pi⌋₊ ≤ ⌈T⌉₊ := by exact_mod_cast hf.trans (hp.trans hc)
  unfold WP.Stable at hs
  dsimp [carrierOrder, huangOrder, carrierComplexity] at *
  omega

lemma graded_order_mono {K t ρ : ℕ} (hK : 1 ≤ K) (ht : 1 ≤ t) (htρ : t ≤ ρ) :
    ((K * t : ℕ) : ℝ) ^ (K * t) ≤ ((K * ρ : ℕ) : ℝ) ^ (K * ρ) := by
  have hb : (1 : ℝ) ≤ (K * ρ : ℕ) := by exact_mod_cast (show 1 ≤ K * ρ by nlinarith)
  calc
    _ ≤ ((K * ρ : ℕ) : ℝ) ^ (K * t) := by gcongr
    _ ≤ _ := pow_le_pow_right₀ hb (Nat.mul_le_mul_left K htρ)

lemma orbital_prefactor_compression (C K ρ : ℕ) (hC : 8 ≤ C) (_hK : 13 ≤ K) (hρ : 1 ≤ ρ) :
    (((K * ρ : ℕ) : ℝ) ^ (K * ρ) + ((C * ρ : ℕ) : ℝ) ^ (C * ρ)) *
      ((C * ρ : ℕ) : ℝ) ^ (C * ρ) ≤
        (((4 * max C K) * ρ : ℕ) : ℝ) ^ ((4 * max C K) * ρ) := by
  let L := max C K
  let A : ℝ := ((4 * L) * ρ : ℕ)
  have hL : 8 ≤ L := hC.trans (le_max_left _ _)
  have hA : 2 ≤ A := by dsimp [A]; exact_mod_cast (show 2 ≤ (4 * L) * ρ by nlinarith)
  have hCl : C ≤ L := le_max_left _ _
  have hKl : K ≤ L := le_max_right _ _
  have hCn : C ≤ 4 * L := by omega
  have hKn : K ≤ 4 * L := by omega
  have hc : ((C * ρ : ℕ) : ℝ) ^ (C * ρ) ≤ A ^ (L * ρ) := by
    calc
      _ ≤ A ^ (C * ρ) := by dsimp [A]; gcongr
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right ρ hCl)
  have hk : ((K * ρ : ℕ) : ℝ) ^ (K * ρ) ≤ A ^ (L * ρ) := by
    calc
      _ ≤ A ^ (K * ρ) := by dsimp [A]; gcongr
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right ρ hKl)
  calc
    _ ≤ (A ^ (L * ρ) + A ^ (L * ρ)) * A ^ (L * ρ) := by gcongr
    _ = 2 * A ^ (2 * (L * ρ)) := by
      rw [show 2 * (L * ρ) = L * ρ + L * ρ by omega, pow_add]
      ring
    _ ≤ A * A ^ (2 * (L * ρ)) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = A ^ (2 * (L * ρ) + 1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by nlinarith : 2 * (L * ρ) + 1 ≤ (4 * L) * ρ)


end WP.V5.Spectral
