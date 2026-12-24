import Papers.WP.Proof.Volumes.FixedGenusBoundaryCoefficients
import Papers.WP.Proof.Volumes.FixedGenusCriticalGamma
import Papers.WP.Proof.Volumes.FixedGenusRateNormalization

/-! The fixed-genus cusp volume admits an inverse-square-root remainder. -/

noncomputable section
open Filter Asymptotics Set
open scoped Topology
universe u v
namespace WP.FixedGenus
open WP.Analysis WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.FixedGenusMarked WP.V5.Stage1.FixedGenusTails

private lemma principalPole_normalized_inverse_rate (k : ℕ) (hk : 0 < k) :
    (fun n : ℕ => realCoeff (principalPole k) n * xCritical ^ n /
      ((n : ℝ) + 1) ^ ((k : ℝ) / 2 - 1) - (Real.Gamma ((k : ℝ) / 2))⁻¹)
      =O[atTop] (fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
  let a := (k : ℝ) / 2 - 1
  let J := Real.Gamma ((k : ℝ) / 2)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hJ : 0 < J := Real.Gamma_pos_of_pos (by positivity)
  obtain ⟨C, x₀, hC, _, hbound⟩ := gamma_ratio_relative_error a 0
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  apply IsBigO.of_bound (C / J)
  filter_upwards [ht.eventually_ge_atTop x₀] with n hn
  let w := (n : ℝ) + 1
  have hw : 0 < w := by positivity
  have hΓ : Real.Gamma w ≠ 0 := (Real.Gamma_pos_of_pos hw).ne'
  have hw' : w ^ a ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
  have h := hbound w hn
  simp only [add_zero, sub_zero, Real.rpow_eq_pow] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw.le),
    principalPole_coeff_gamma k hk]
  change |Real.Gamma ((n : ℝ) + (k : ℝ) / 2) / (J * Real.Gamma w) / w ^ a - J⁻¹| ≤
    C / J * w⁻¹
  rw [show (n : ℝ) + (k : ℝ) / 2 = w + a by dsimp [w, a]; ring,
    show Real.Gamma (w + a) / (J * Real.Gamma w) / w ^ a - J⁻¹ =
      (Real.Gamma (w + a) / (Real.Gamma w * w ^ a) - 1) / J by
        field_simp [hJ.ne', hΓ, hw'], abs_div, abs_of_pos hJ,
    show C / J * w⁻¹ = C / w / J by ring]
  exact div_le_div_of_nonneg_right h hJ.le

private lemma cusp_marked_five_rate (P : PsiTheory) (g : ℕ) :
    ∃ L : ℝ, 0 < L ∧ (fun n : ℕ => realCoeff (iteratedDeriv 5 (Phi P g)) n * xCritical ^ n /
      ((n : ℝ) + 1) ^ ((5 * (g : ℝ) - 5) / 2 + 5 - 1) - L)
      =O[atTop] (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨d⟩ := exists_criticalFoldData
  let k := complexity g 5 + dimension g 5
  let β := (k : ℝ) / 2 - 1
  let γ := ((k - 1 : ℕ) : ℝ) / 2 - 1
  let c := criticalCoefficient P g 5 / d.c ^ k
  let u : ℕ → ℝ := fun n => (n : ℝ) + 1
  let V : ℕ → ℝ := fun n => realCoeff (iteratedDeriv 5 (Phi P g)) n * xCritical ^ n / u n ^ β
  let W : ℕ → ℝ := fun n => realCoeff (principalPole k) n * xCritical ^ n / u n ^ β
  have hk : 5 ≤ k := by dsimp [k, complexity, dimension]; omega
  have hkR : 5 ≤ (k : ℝ) := by exact_mod_cast hk
  have hs : Stable g 5 := by unfold Stable; omega
  have hc : 0 < c := div_pos (criticalCoefficient_pos P g 5 hs) (pow_pos d.c_pos _)
  have hΓ : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hγβ : γ = β - 1 / 2 := by
    dsimp [γ, β]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
  have hγ : 0 ≤ γ := by rw [hγβ]; dsimp [β]; linarith
  have hβg : β = (5 * (g : ℝ) - 5) / 2 + 5 - 1 := by
    dsimp [β, k, complexity, dimension]
    rw [show 2 * g + 5 - 2 = 2 * g + 3 by omega, show 3 * g + 5 - 3 = 3 * g + 2 by omega]
    push_cast
    ring
  obtain ⟨D, hD, hcoeff⟩ := cusp_marked_principal_sharp_error d P g 5 hs
    (show 4 ≤ complexity g 5 + dimension g 5 from by omega)
  have hsmall : (fun n => V n - c * W n) =O[atTop] (fun n => u n ^ (-(1 / 2) : ℝ)) := by
    apply IsBigO.of_bound (D * 2 ^ γ)
    filter_upwards with n
    have hu : 0 < u n := by positivity
    have hpow : 0 < u n ^ β := Real.rpow_pos_of_pos hu _
    have hx : 0 < xCritical ^ n := pow_pos critical_x_pos _
    have he := hcoeff n
    change |realCoeff (iteratedDeriv 5 (Phi P g)) n - c * realCoeff (principalPole k) n| *
      xCritical ^ n ≤ D * ((n : ℝ) + 2) ^ γ at he
    have hm : ((n : ℝ) + 2) ^ γ ≤ (2 * u n) ^ γ := by
      apply Real.rpow_le_rpow (by positivity) _ hγ
      dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu.le _)]
    change |V n - c * W n| ≤ _
    unfold V W
    rw [show _ * xCritical ^ n / u n ^ β - c * (_ * xCritical ^ n / u n ^ β) =
      (realCoeff (iteratedDeriv 5 (Phi P g)) n - c * realCoeff (principalPole k) n) *
        xCritical ^ n / u n ^ β by ring, abs_div, abs_mul, abs_of_pos hx, abs_of_pos hpow]
    calc
      _ ≤ D * ((n : ℝ) + 2) ^ γ / u n ^ β := div_le_div_of_nonneg_right he hpow.le
      _ ≤ D * (2 * u n) ^ γ / u n ^ β :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hD.le) hpow.le
      _ = (D * 2 ^ γ) * (u n ^ γ / u n ^ β) := by
        rw [Real.mul_rpow (by norm_num) hu.le]
        ring
      _ = _ := by rw [← Real.rpow_sub hu, hγβ, show β - 1 / 2 - β = -(1 / 2) by ring]
  have hGamma := ((principalPole_normalized_inverse_rate k (by omega)).trans
    inverse_succ_bigO_inverse_sqrt).const_mul_left c
  have hsum := hsmall.add hGamma
  refine ⟨c * (Real.Gamma ((k : ℝ) / 2))⁻¹, mul_pos hc (inv_pos.mpr hΓ), ?_⟩
  rw [← hβg]
  apply hsum.congr_left
  intro n
  change V n - c * W n + c * (W n - (Real.Gamma ((k : ℝ) / 2))⁻¹) = _
  change _ = V n - c * (Real.Gamma ((k : ℝ) / 2))⁻¹
  ring

private lemma shift_five_inverse_sqrt_bound :
    (fun n : ℕ => (((n - 5 : ℕ) : ℝ) + 1) ^ (-(1 / 2) : ℝ)) =O[atTop]
      (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) := by
  apply IsBigO.of_bound (6 ^ (1 / 2 : ℝ))
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
  let u := ((n - 5 : ℕ) : ℝ) + 1
  let w := (n : ℝ) + 1
  have hu : 0 < u := by positivity
  have hw : 0 < w := by positivity
  have hwu : w ≤ 6 * u := by
    dsimp [w, u]; rw [Nat.cast_sub hn]; norm_num
    linarith [show (5 : ℝ) ≤ n by exact_mod_cast hn]
  have he := Real.rpow_le_rpow_of_nonpos (div_pos hw (by norm_num))
    (show w / 6 ≤ u by linarith) (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
  change ‖u ^ (-(1 / 2) : ℝ)‖ ≤ 6 ^ (1 / 2 : ℝ) * ‖w ^ (-(1 / 2) : ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu.le _),
    abs_of_nonneg (Real.rpow_nonneg hw.le _)]
  refine he.trans_eq ?_
  rw [Real.div_rpow hw.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6),
    div_inv_eq_mul, mul_comm]

/-- The original cusp volume has an inverse-square-root remainder for every
fixed genus, including zero and one. -/
theorem fixed_genus_cusp_inverse_sqrt_rate (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (g : ℕ) : ∃ B : ℝ, 0 < B ∧
      (fun n : ℕ => cuspVolume G g n / fixedGenusCuspScale g n - B)
        =O[atTop] (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨L, hL, h⟩ := cusp_marked_five_rate P g
  let V : ℕ → ℝ := fun n => fixedGenusMarkedCoefficient P G g 5 n * xCritical ^ n /
    Real.rpow ((n : ℝ) + 1) ((5 * (g : ℝ) - 5) / 2 + 5 - 1)
  let X₅ := xCritical ^ 5
  let B := L * X₅
  let Q : ℕ → ℝ := fun n =>
    (((n + 5).factorial : ℝ) / ((n.factorial : ℝ) * ((n : ℝ) + 1)^5)) *
      Real.rpow (((n : ℝ) + 1 + 5) / ((n : ℝ) + 1)) ((5 * (g : ℝ) - 7) / 2)
  let E : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)
  have hV : (fun n => V n - L) =O[atTop] E := by
    apply h.congr_left
    intro n
    have hs : Stable g (n + 5) := by unfold Stable; omega
    unfold V
    rw [derivative_coefficient_volume, fixedGenusMarkedCoefficient, ite_eq_left hs,
      Geometry.cuspVolume_eq_volumeModel P G g _ hs]
    rfl
  have hq : (fun n => Q n - 1) =O[atTop] E := by
    have h₀ := (shifted_normalization_error 5 ((5 * (g : ℝ) - 7) / 2)).trans
      inverse_succ_bigO_inverse_sqrt
    simpa only [Q, E, Nat.cast_ofNat] using h₀
  have hQ : Tendsto Q atTop (𝓝 1) := by
    simpa only [Q, Nat.cast_ofNat, one_mul] using
      (factorial_ratio_tendsto 5).mul (shifted_power_ratio_tendsto 5 ((5 * (g : ℝ) - 7) / 2))
  have hQlow : ∀ᶠ n in atTop, 1 / 2 ≤ Q n := hQ.eventually (eventually_ge_nhds (by norm_num))
  have hX : 0 < X₅ := pow_pos critical_x_pos _
  have hB : 0 < B := mul_pos hL hX
  have hN := (hV.const_mul_left X₅).sub (hq.const_mul_left B)
  obtain ⟨C, hC, hbound⟩ := hN.exists_pos
  have hshift : (fun n => cuspVolume G g (n + 5) / fixedGenusCuspScale g (n + 5) - B)
      =O[atTop] E := by
    apply IsBigO.of_bound (2 * C)
    filter_upwards [hQlow, hbound.bound] with n hn hD
    have hqpos : 0 < Q n := by linarith
    have hs : Stable g (n + 5) := by unfold Stable; omega
    have he := eventual_stable_normalization P G g 5 n hs
    norm_num only [Nat.cast_ofNat] at he
    change V n = (cuspVolume G g (n + 5) / fixedGenusCuspScale g (n + 5)) * _ * _ / X₅ at he
    rw [mul_assoc] at he
    change V n = (cuspVolume G g (n + 5) / fixedGenusCuspScale g (n + 5)) * Q n / X₅ at he
    have he' : cuspVolume G g (n + 5) / fixedGenusCuspScale g (n + 5) - B =
        ((V n - L) * X₅ - B * (Q n - 1)) / Q n := by
      rw [he]
      dsimp [B]
      field_simp [hqpos.ne', hX.ne']
      ring
    change ‖cuspVolume G g (n + 5) / fixedGenusCuspScale g (n + 5) - B‖ ≤ 2 * C * ‖E n‖
    rw [he', norm_div, Real.norm_eq_abs (Q n), abs_of_pos hqpos]
    apply (div_le_iff₀ hqpos).mpr
    have hD' : ‖(V n - L) * X₅ - B * (Q n - 1)‖ ≤ C * ‖E n‖ := by
      simpa only [mul_comm X₅] using hD
    have hstep := mul_le_mul_of_nonneg_right hn (show 0 ≤ 2 * C * ‖E n‖ by positivity)
    have heq : 1 / 2 * (2 * C * ‖E n‖) = C * ‖E n‖ := by ring
    rw [heq, mul_comm (Q n)] at hstep
    exact hD'.trans hstep
  refine ⟨B, hB, ?_⟩
  refine ((hshift.comp_tendsto (tendsto_sub_atTop_nat 5)).trans
    shift_five_inverse_sqrt_bound).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_ge_atTop (5 : ℕ)] with n hn
  change cuspVolume G g ((n - 5) + 5) / fixedGenusCuspScale g ((n - 5) + 5) - B = _
  rw [Nat.sub_add_cancel hn]

end WP.FixedGenus
