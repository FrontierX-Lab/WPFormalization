import Papers.WP.Proof.Marked.SharpProfileAllOrders
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.SharpPhysicalBoundaryTransfer

/-! Transport the sharp profile expansion at complexity to literal inverse
genus, as required for the actual physical boundary and shifted volume. -/

noncomputable section
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.HigherOrder WP.HigherOrder.V5 PowerSeries Finset Filter

private theorem sharp_numerical_scale_dominates (M Q : ℝ) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ J p : ℕ,
      16*Q*(M+1)^3*((J:ℝ)+1)^3*((p:ℝ)+1) ≤ sharpProfileScale b J p := by
  let b := 3+⌈16*Q*(M+1)^3⌉₊
  have hb : 3 ≤ b := by unfold b; omega
  have hb' : (3:ℝ) ≤ b := by exact_mod_cast hb
  have hMajor : 16*Q*(M+1)^3 ≤ (b:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈16*Q*(M+1)^3⌉₊ ≤ b by unfold b; omega))
  refine ⟨b,by omega,?_⟩
  intro J p
  let x := (J:ℝ)+1
  have hX : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hb₁ : (1:ℝ) ≤ b := by linarith
  have hBX : 1 ≤ (b:ℝ)*x := one_le_mul_of_one_le_of_one_le hb₁ hX
  have hB3 : (b:ℝ) ≤ (b:ℝ)^3 := by simpa only [pow_one] using pow_le_pow_right₀ hb₁ (by decide : 1≤3)
  have hP : 0 ≤ (p:ℝ)+1 := by positivity
  calc
    _ ≤ (b:ℝ)^3*x^3*((p:ℝ)+1) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hMajor.trans hB3) (by unfold x; positivity)) hP
    _ = ((b:ℝ)*x)^3*((p:ℝ)+1) := by rw [mul_pow]
    _ ≤ ((b:ℝ)*x)^b*((p:ℝ)+1) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBX hb) hP
    _ = _ := by unfold sharpProfileScale x; push_cast; rfl

set_option maxHeartbeats 1000000 in
theorem actual_sharp_numerical_profile_expansion (P : PsiTheory) :
    SharpNumericalProfileExpansion P := by
  obtain ⟨M,Q,hM,hQ,hActual⟩ := actual_sharp_profile_all_orders P
  obtain ⟨b,hb,hScale⟩ := sharp_numerical_scale_dominates M Q
  have hM0 : 0 ≤ M := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  refine ⟨b,hb,?_⟩
  intro p hp
  let c := (2-(p:ℝ))/2
  let F (d : Fin p → ℕ) := PowerSeries.rescale (1/2:ℝ) (formalProfile P 0 (List.ofFn d))
  let T (d : Fin p → ℕ) := complexityShift c (F d)
  let a (d : Fin p → ℕ) (j : ℕ) := PowerSeries.coeff j (T d)
  have hc : |c| ≤ (p:ℝ)+1 := by
    apply abs_le.mpr
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
    unfold c
    constructor <;> linarith
  have hY : (0:ℝ) ∈ Set.Icc 0 y₀ := ⟨le_rfl,y₀_pos.le⟩
  refine ⟨a,?_⟩
  constructor
  · intro d
    change PowerSeries.coeff 0 (complexityShift c (F d)) = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff,complexityShift_constant,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [F,PowerSeries.coeff_rescale,pow_zero,one_mul,formalProfile,
      PowerSeries.coeff_mk,profileCoefficient_zero]
  intro J hJ
  let B := sharpProfileScale b J p
  let X (d : Fin p → ℕ) := 1+∑ i,(d i:ℝ)
  let R (d : Fin p → ℕ) := Q*sharpProfileOrderWeight M J (List.ofFn d)
  have hX (d : Fin p → ℕ) : 1 ≤ X d := le_add_of_nonneg_right (by positivity)
  have hL (d : Fin p → ℕ) : 1 ≤ (List.ofFn d).length := by simpa only [List.length_ofFn] using hp
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hMJ : (1:ℝ) ≤ M*J := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) hJ'
  have hBase (d : Fin p → ℕ) : (p:ℝ)+1 ≤ R d := by
    have hK : (p:ℝ)+1 ≤ (p:ℝ)+M*J := add_le_add le_rfl hMJ
    have hW : (p:ℝ)+M*J ≤ sharpProfileOrderWeight M J (List.ofFn d) := by
      unfold sharpProfileOrderWeight
      rw [List.length_ofFn]
      apply le_mul_of_one_le_right (by positivity)
      apply one_le_pow₀
      linarith only [hMJ,Nat.cast_nonneg (α := ℝ) (List.ofFn d).sum]
    exact (hK.trans hW).trans (le_mul_of_one_le_left
      (sharpProfileOrderWeight_nonneg hM0 _ _) (by linarith))
  have hR (d : Fin p → ℕ) : 0 ≤ R d := (by positivity : 0 ≤ (p:ℝ)+1).trans (hBase d)
  have hBP : (p:ℝ)+1 ≤ B := by
    have hA : 1 ≤ 16*Q*(M+1)^3*((J:ℝ)+1)^3 := by
      have h₁ : (1:ℝ) ≤ 16*Q := by linarith
      have h₂ : (1:ℝ) ≤ (M+1)^3 := one_le_pow₀ (by linarith)
      have h₃ : (1:ℝ) ≤ ((J:ℝ)+1)^3 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ h₂) h₃
    exact (le_mul_of_one_le_left (by positivity) hA).trans (hScale J p)
  have hMajor (d : Fin p → ℕ) : 16*R d ≤ B*(X d)^2 := by
    let z := (M+1)*((J:ℝ)+1)
    have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le (by linarith)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hcast : (((List.ofFn d).sum:ℕ):ℝ) = ∑ i,(d i:ℝ) := by
      rw [List.sum_ofFn,Nat.cast_sum]
    have hP : (p:ℝ)+M*J ≤ z*((p:ℝ)+1) := by
      have hZ : M*J ≤ z := by
        unfold z
        nlinarith only [hM0,hJ']
      nlinarith only [hZ,mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) p)]
    have hD : (((List.ofFn d).sum:ℕ):ℝ)+M*J ≤ z*X d := by
      have hZ : M*J ≤ z := by
        unfold z
        nlinarith only [hM0,hJ']
      rw [hcast]
      unfold X
      nlinarith only [hZ,mul_le_mul_of_nonneg_right hz
        (sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin p))) => Nat.cast_nonneg (α := ℝ) (d i))]
    have he : sharpProfileOrderWeight M J (List.ofFn d) ≤ z^3*((p:ℝ)+1)*(X d)^2 := by
      unfold sharpProfileOrderWeight
      rw [List.length_ofFn]
      have hP0 : 0 ≤ z*((p:ℝ)+1) := by positivity
      have hf := mul_le_mul hP (pow_le_pow_left₀ (by positivity) hD 2) (by positivity) hP0
      exact hf.trans_eq (by ring)
    calc
      _ ≤ 16*Q*(z^3*((p:ℝ)+1)*(X d)^2) := by
        unfold R
        have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ 16*Q by positivity)
        linarith only [ht]
      _ = (16*Q*(M+1)^3*((J:ℝ)+1)^3*((p:ℝ)+1))*(X d)^2 := by unfold z; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hScale J p) (sq_nonneg _)
  have hCoef (d : Fin p → ℕ) (j : ℕ) (hj : j ≤ J) :
      |PowerSeries.coeff j (F d)| ≤ (R d)^j := by
    let v := List.ofFn d
    have hb (i : ℕ) (hi : i ≤ J) : 0 ≤ sharpProfileOrderWeight M i v ∧
        sharpProfileOrderWeight M i v ≤ sharpProfileOrderWeight M J v :=
      ⟨sharpProfileOrderWeight_nonneg hM0 _ _,sharpProfileOrderWeight_mono hM0 _ hi⟩
    have hp' (j : ℕ) : |PowerSeries.coeff j (formalProfile P 0 v)| ≤
        (Q*sharpProfileOrderWeight M j v)^j := by
      by_cases hj0 : j=0
      · simp [hj0,formalProfile,profileCoefficient_zero]
      · simp only [formalProfile,PowerSeries.coeff_mk]
        apply profile_coefficient_bound_of_eventual_remainder P v (hL d) 0 hY
        filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
        have hst : Stable g v.length := by unfold Stable; omega
        exact (hActual j (by omega) g v (hL d) hst 0 hY).trans_eq (div_pow _ _ _)
    unfold F
    rw [PowerSeries.coeff_rescale,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    refine ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans
      (hp' j)).trans ?_
    exact pow_le_pow_left₀ (mul_nonneg hQ0 (hb j hj).1)
      (mul_le_mul_of_nonneg_left (hb j hj).2 hQ0) _
  constructor
  · intro d j hj
    have h := scalar_shift_coefficient_bound (F d) c (R d) (hR d) (hc.trans (hBase d)) J (hCoef d) j hj
    apply h.trans
    have hb' : 4*R d ≤ B*(X d)^2 := by linarith only [hMajor d,hR d]
    exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) (hR d)) hb' _).trans_eq
      (by rw [mul_pow,← pow_mul])
  · intro g hg k hk hkJ d
    let v := List.ofFn d
    let h : ℝ := complexity g v.length
    have hB2 : 2 ≤ B := by
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
      linarith only [hBP,hp']
    have hg0 : (0:ℝ) < g := by linarith
    have hg2 : 2 ≤ g := by exact_mod_cast hB2.trans hg
    have hst : Stable g v.length := by unfold Stable; omega
    have hComplex : h = 2*((g:ℝ)-c) := by
      have hx := Nat.sub_add_cancel (show 2 ≤ 2*g+p by omega)
      have he : (((2*g+p-2:ℕ):ℝ))+2=2*(g:ℝ)+p := by exact_mod_cast hx
      simpa only [h,v,List.length_ofFn,complexity,c] using (show
        (((2*g+p-2:ℕ):ℝ)) = 2*((g:ℝ)-(2-(p:ℝ))/2) by linarith)
    have hHg : (g:ℝ) ≤ h := by
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
      rw [hComplex]
      unfold c
      linarith only [hB2,hg,hp']
    have hC2 : 2*|c| ≤ (g:ℝ) := by
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
      have hc' : 2*|c| ≤ (p:ℝ)+1 := by
        unfold c
        rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        have he : |2-(p:ℝ)| ≤ (p:ℝ)+1 := abs_le.mpr ⟨by linarith,by linarith⟩
        linarith only [he]
      exact (hc'.trans hBP).trans hg
    have hRescale : truncationValue (F d) k (1/((g:ℝ)-c)) =
        truncationValue (formalProfile P 0 v) k (1/h) := by
      unfold truncationValue F
      apply sum_congr rfl
      intro i _
      rw [PowerSeries.coeff_rescale,mul_assoc,mul_left_comm ((1/2:ℝ)^i),← mul_pow,hComplex]
      congr 2
      have haff : (g:ℝ)-c ≠ 0 := by linarith only [hg0,hHg,hComplex]
      field_simp
    have hActual' := hActual k hk g v (hL d) hst 0 hY
    have hFresh : |profile P g v 0-truncationValue (F d) k (1/((g:ℝ)-c))| ≤ (R d/(g:ℝ))^k := by
      rw [hRescale]
      apply hActual'.trans
      have hh : 0 < h := hg0.trans_le hHg
      refine pow_le_pow_left₀
        (div_nonneg (mul_nonneg hQ0 (sharpProfileOrderWeight_nonneg hM0 _ _)) hh.le) ?_ _
      have hS := sharpProfileOrderWeight_mono hM0 v hkJ
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS hQ0) hh.le).trans
        (div_le_div_of_nonneg_left (hR d) hg0 hHg)
    have hShift := inverse_scale_shift_error (F d) (g:ℝ) c (R d) 1 hg0
      (hc.trans (hBase d)) hC2 zero_le_one k hk (fun j hj => by
        simpa only [one_mul] using hCoef d j (hj.le.trans hkJ))
    rw [one_mul] at hShift
    have hSum : (R d/(g:ℝ))^k+(8*R d/(g:ℝ))^k ≤ (16*R d/(g:ℝ))^k := by
      have hc₀ := div_nonneg (hR d) hg0.le
      have h₁ : (R d/(g:ℝ))^k ≤ (8*R d/(g:ℝ))^k :=
        pow_le_pow_left₀ hc₀ (div_le_div_of_nonneg_right (by linarith only [hR d]) hg0.le) _
      have h₂ : (2:ℝ) ≤ (2:ℝ)^k := by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num) hk
      have h8 : 0 ≤ 8*R d/(g:ℝ) :=
        div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (hR d)) hg0.le
      have he := mul_le_mul_of_nonneg_right h₂ (pow_nonneg h8 k)
      have hh : (2:ℝ)^k*(8*R d/(g:ℝ))^k = (16*R d/(g:ℝ))^k := by rw [← mul_pow]; congr 1; ring
      linarith only [he,hh,h₁]
    have hFin : |profile P g v 0-truncationValue (T d) k (1/(g:ℝ))| ≤
        (16*R d/(g:ℝ))^k :=
      ((abs_sub_le _ _ _).trans (add_le_add hFresh hShift)).trans hSum
    rw [truncationValue_at_inverse] at hFin
    refine hFin.trans ((pow_le_pow_left₀
      (div_nonneg (mul_nonneg (by norm_num) (hR d)) hg0.le)
      (div_le_div_of_nonneg_right (hMajor d) hg0.le) _).trans_eq ?_)
    change (B*(X d)^2/(g:ℝ))^k=(B/(g:ℝ))^k*(X d)^(2*k)
    rw [show B*(X d)^2/(g:ℝ)=(B/(g:ℝ))*(X d)^2 by ring,mul_pow,← pow_mul]

end WP.V5.Spectral.LeadingPantsVolumeProof
