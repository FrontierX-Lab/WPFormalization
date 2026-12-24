import Papers.WP.Proof.HigherOrder.AsymptoticUniqueness
import Papers.WP.Proof.HigherOrder.ScalarScaledRemainders
import Papers.WP.Proof.HigherOrder.RemainderStateBounds

/-! Fixed real asymptotic series multiply along a common inverse scale. -/

noncomputable section
namespace WP.HigherOrder
open Finset Filter PowerSeries

theorem has_inverse_power_series_expansion_mul (f g s : ℕ → ℝ) (F G : Series)
    (hs : Tendsto s atTop atTop)
    (hf : HasInversePowerExpansion f s (fun j => PowerSeries.coeff j F))
    (hg : HasInversePowerExpansion g s (fun j => PowerSeries.coeff j G)) :
    HasInversePowerExpansion (fun n => f n*g n) s (fun j => PowerSeries.coeff j (F*G)) := by
  intro J
  let L := J+1
  have hG (j : Fin L) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      0 < s n ∧ |g n-truncationValue G (j.val+1) (1/s n)| ≤ C/(s n)^(j.val+1) := by
    obtain ⟨C,hC,N,hN⟩ := hg j.val
    exact ⟨C,hC,eventually_atTop.mpr ⟨N,fun n hn => by
      simpa only [truncationValue_at_inverse] using hN n hn⟩⟩
  choose b hB hStep using hG
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ j : Fin L, 0 < s n ∧
      |g n-truncationValue G (j.val+1) (1/s n)| ≤ b j/(s n)^(j.val+1) :=
    Filter.eventually_all.mpr hStep
  obtain ⟨C,hC,N,hN⟩ := hf J
  let zeroIndex : Fin L := ⟨0,by unfold L; omega⟩
  let X := |PowerSeries.coeff 0 G|+b zeroIndex
  have hX : 0 ≤ X := add_nonneg (abs_nonneg _) (hB zeroIndex).le
  let e (k : ℕ) : ℝ := if hk : k ≤ L then b ⟨k-1,by unfold L at *; omega⟩ else 0
  have he (k : ℕ) : 0 ≤ e k := by unfold e; split_ifs; exact (hB _).le; exact le_rfl
  let c (k : ℕ) := |PowerSeries.coeff k F|
  let R := C*X+∑ k ∈ range L,c k*e (L-k)
  have hR : 0 ≤ R := add_nonneg (mul_nonneg hC.le hX)
    (sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (he _))
  refine ⟨R+1,by linarith,?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N,hAll,hs.eventually (eventually_ge_atTop (1:ℝ))]
    with n hn hAlln ht
  obtain ⟨ht₀,hF⟩ := hN n hn
  refine ⟨ht₀,?_⟩
  have hG₀ : |g n-PowerSeries.coeff 0 G| ≤ b zeroIndex/s n := by
    simpa only [zeroIndex,Fin.val_mk,zero_add,truncationValue_at_inverse,sum_range_succ,
      sum_range_zero,zero_add,pow_zero,div_one,pow_one] using (hAlln zeroIndex).2
  have hBound : |g n| ≤ X := by
    rw [← sub_add_cancel (g n) (PowerSeries.coeff 0 G)]
    apply (abs_add_le _ _).trans
    have h := hG₀.trans (div_le_self (hB zeroIndex).le ht)
    dsimp only [X]
    linarith
  have hGerr (k : ℕ) (hk : 1 ≤ k) (hkL : k ≤ L) :
      |g n-truncationValue G k (1/s n)| ≤ e k/(s n)^k := by
    have hidx : k-1 < L := by omega
    have h := (hAlln ⟨k-1,hidx⟩).2
    simpa only [e,dite_eq_left hkL,Fin.val_mk,Nat.sub_add_cancel hk] using h
  have hp := product_remainder_scaled_bound_uniform (f n) (g n) F G L (by unfold L; omega)
    1 (s n) X C c e zero_le_one ht₀ hX hC.le (fun _ => abs_nonneg _) he hBound
    (by simpa only [one_pow,mul_one,truncationValue_at_inverse] using hF)
    (fun k _ => by simp only [c,one_pow,mul_one]; exact le_rfl)
    (fun k hk hkL => by simpa only [one_pow,mul_one] using hGerr k hk hkL)
  rw [← truncationValue_at_inverse]
  exact (hp.trans_eq (by unfold R; rw [one_pow]; ring)).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end WP.HigherOrder
