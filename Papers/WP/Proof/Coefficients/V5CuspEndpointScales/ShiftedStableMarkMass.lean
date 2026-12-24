import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.StableGraphMassScale

/-! At the parent saddle the actual mass of a fixed shifted stable marking
has the same local-limit constant. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace WP.V5.Stage1.CuspEndpoint
open Set Filter WP.Analysis WP.RandomGeometry
open WP.V5.Stage1.BoundaryGraph
open scoped Topology

/-- A fixed genus deficit, any fixed positive marking and a fixed
cusp shift leave the exact endpoint point-mass constant unchanged. -/
theorem actual_shifted_stable_mark_mass_endpoint (P : PsiTheory)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun m => (ns m:ℝ)/(gs m:ℝ)) atTop atTop)
    (d p a : ℕ) (hp : 1 ≤ p) :
    let x := fun m => primitiveSaddleX (gs m) (ns m)
    Tendsto (fun m => cuspMass P (gs m-d) p (ns m-a) (x m) /
      ((1-x m/xCritical)/Real.sqrt (gs m))) atTop
      (𝓝 ((1/Real.sqrt (2*Real.pi))/Real.sqrt (5/2:ℝ))) := by
  intro x
  let H₀ (m : ℕ) := (complexity (gs m) 1:ℝ)
  let H (m : ℕ) := (complexity (gs m-d) p:ℝ)
  let D : ℝ := 2*(d:ℝ)+1-p
  let ε (m : ℕ) := 1-x m/xCritical
  let scale (m : ℕ) := ε m/Real.sqrt (gs m)
  let σ₀ (m : ℕ) := Real.sqrt (H₀ m*euler Psi (x m))
  let σ (m : ℕ) := Real.sqrt (H m*euler Psi (x m))
  let q (m : ℕ) := ((ns m-a:ℕ):ℝ)
  let δ (m : ℕ) := (q m-H m*Psi (x m))/σ m
  have hx := leading_parent_saddle_eventual_spec gs ns hg hd
  have hNear := parent_saddle_tendsto gs ns x hg hd hx
  have hn := cusp_count_tendsto gs ns hg hd
  have hnNat := tendsto_natCast_atTop_iff.mp hn
  have hg' := hg.eventually_ge_atTop (d+2)
  have hH₀ := (complexity_real_tendsto_atTop 1).comp hg
  have hComplexity : ∀ᶠ m in atTop, H m = H₀ m-D ∧ 0 < H₀ m ∧ 0 < H m := by
    filter_upwards [hg'] with m hm
    have hN₀ : complexity (gs m) 1+1 = 2*gs m := by unfold complexity; omega
    have hN : complexity (gs m-d) p+2 = 2*(gs m-d)+p := by unfold complexity; omega
    have hN₀R := congrArg (fun t : ℕ => (t:ℝ)) hN₀
    have hNR := congrArg (fun t : ℕ => (t:ℝ)) hN
    push_cast at hN₀R hNR
    rw [Nat.cast_sub (by omega : d ≤ gs m)] at hNR
    have hg2 : (2:ℝ) ≤ gs m := by exact_mod_cast (show 2 ≤ gs m by omega)
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
    have hgD : (d:ℝ)+2 ≤ gs m := by exact_mod_cast hm
    dsimp only [H,H₀,D]
    exact ⟨by linarith,by linarith,by linarith⟩
  have hRatio : Tendsto (fun m => H m/H₀ m) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub (hH₀.const_div_atTop D)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hComplexity] with m hm
    change 1-D/H₀ m = H m/H₀ m
    rw [hm.1]
    field_simp [hm.2.1.ne']
  have hH : Tendsto H atTop atTop := by
    have h := tendsto_atTop_add_const_right _ (-D) hH₀
    apply h.congr'
    filter_upwards [hComplexity] with m hm
    change H₀ m + -D = H m
    rw [hm.1,sub_eq_add_neg]
  have hWidth : Tendsto (fun m => (σ m)⁻¹/scale m) atTop
      (𝓝 (Real.sqrt (5/2:ℝ))⁻¹) := by
    have h := (actual_parent_inverse_sigma_endpoint gs ns hg hd).div hRatio.sqrt (by norm_num)
    simp only [Real.sqrt_one,div_one] at h
    apply h.congr'
    filter_upwards [hComplexity,hx] with m hm hx'
    have hv : 0 < euler Psi (x m) :=
      mul_pos hx'.1.1 (Psi_deriv_pos_interior _ ⟨hx'.1.1.le,hx'.1.2⟩)
    have hσ₀ : 0 < σ₀ m := Real.sqrt_pos.mpr (mul_pos hm.2.1 hv)
    have hr : 0 < Real.sqrt (H m/H₀ m) := Real.sqrt_pos.mpr (div_pos hm.2.2 hm.2.1)
    have he : σ m = Real.sqrt (H m/H₀ m)*σ₀ m := by
      rw [←Real.sqrt_mul (div_nonneg hm.2.2.le hm.2.1.le)]
      change Real.sqrt (H m*euler Psi (x m)) =
        Real.sqrt ((H m/H₀ m)*(H₀ m*euler Psi (x m)))
      congr 1
      field_simp [hm.2.1.ne']
    change (σ₀ m)⁻¹/scale m/Real.sqrt (H m/H₀ m) = (σ m)⁻¹/scale m
    rw [he]
    field_simp [hσ₀.ne',hr.ne']
  have hRootInv := (Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hg)).const_div_atTop (1:ℝ)
  have hScale : Tendsto scale atTop (𝓝 0) := by
    have hh := ((hNear.mono_right nhdsWithin_le_nhds).div_const xCritical).const_sub 1
    rw [div_self xCritical_pos_parameter.ne',sub_self] at hh
    simpa only [scale,ε,div_eq_mul_inv,one_div,one_mul,mul_zero,Function.comp_def] using hh.mul hRootInv
  have hInv : Tendsto (fun m => (σ m)⁻¹) atTop (𝓝 0) := by
    have h := hWidth.mul hScale
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hx,hg'] with m hm hgm
    have hs : 0 < scale m :=
      div_pos ((sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hm.1.2))) (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < gs m by omega)))
    exact div_mul_cancel₀ _ hs.ne'
  have hPsiInv : Tendsto (fun m => Psi (x m)/σ m) atTop (𝓝 0) := by
    have h := ((critical_Psi_epsilon_tendsto.comp hNear).mul hWidth).mul hRootInv
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [hx,hg'] with m hm hgm
    have hgpos : 0 < Real.sqrt (gs m) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < gs m by omega))
    have hεpos : 0 < ε m := (sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hm.1.2))
    change (Psi (x m)*ε m)*((σ m)⁻¹/(ε m/Real.sqrt (gs m)))*(1/Real.sqrt (gs m)) = _
    field_simp [hεpos.ne',hgpos.ne']
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := (hInv.const_mul (1-(a:ℝ))).add (hPsiInv.const_mul D)
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [hx,hComplexity,hg',hnNat.eventually_ge_atTop a] with m hm hhm hgm hnm
    have he : H₀ m*Psi (x m) = (ns m:ℝ)-1 := by
      dsimp only [H₀]
      rw [primitive_complexity _ (by omega)]
      exact hm.2
    change (1-(a:ℝ))*(σ m)⁻¹+D*(Psi (x m)/σ m) =
      (q m-H m*Psi (x m))/σ m
    simp only [q, Nat.cast_sub hnm]
    simp only [hhm.1,sub_mul,he,div_eq_mul_inv]
    ring
  have hMean : Tendsto (fun m => H m*Psi (x m)) atTop atTop := by
    have hN : Tendsto (fun m => ((ns m:ℝ)-1)/2) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-1:ℝ) hn).atTop_div_const (by norm_num)
    apply tendsto_atTop_mono' atTop ?_ hN
    filter_upwards [hRatio.eventually (eventually_gt_nhds (by norm_num : (1/2:ℝ)<1)),
      hComplexity,hx,hg',hnNat.eventually_ge_atTop 1] with m hR hC hm hgm hnm
    have hHalf := (lt_div_iff₀ hC.2.1).mp hR
    have hs : H₀ m*Psi (x m) = (ns m:ℝ)-1 := by
      dsimp only [H₀]
      rw [primitive_complexity _ (by omega)]
      exact hm.2
    have hn1 : (1:ℝ) ≤ ns m := by exact_mod_cast hnm
    have hProd : 0 ≤ Psi (x m)*H₀ m := by
      rw [mul_comm,hs]
      exact sub_nonneg.mpr hn1
    have hΨ : 0 ≤ Psi (x m) := nonneg_of_mul_nonneg_left hProd hC.2.1
    calc
      ((ns m:ℝ)-1)/2 = ((1/2:ℝ)*H₀ m)*Psi (x m) := by rw [mul_assoc,hs]; ring
      _ ≤ H m*Psi (x m) := mul_le_mul_of_nonneg_right hHalf.le hΨ
  let size (m : ℕ) := min (H m) (H m*Psi (x m))
  have hsize : Tendsto size atTop atTop := tendsto_inf_atTop atTop hH hMean
  obtain ⟨C,κ,M,_,hκ,_,hLocal⟩ := quantitative_cusp_local P p hp
  have hError : Tendsto (fun m => C*(size m)^(-κ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((tendsto_rpow_neg_atTop hκ).comp hsize).const_mul C
  let normMass (m : ℕ) := σ m*cuspMass P (gs m-d) p (ns m-a) (x m)
  let model (m : ℕ) := Real.exp (-(δ m)^2/2)/Real.sqrt (2*Real.pi)
  have hClose : Tendsto (fun m => normMass m-model m) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hError
    filter_upwards [hx,hsize.eventually_ge_atTop M] with m hm hM
    have h := hLocal (gs m-d) (x m) hm.1 hM ((ns m-a:ℕ):ℤ)
    simpa only [Int.natCast_nonneg,ite_true,Int.toNat_natCast,Int.cast_natCast,
      Real.norm_eq_abs,normMass,model,σ,H,q,δ,div_pow,Real.rpow_eq_pow,
      neg_div,div_div,mul_comm (2:ℝ),size] using h
  have hModel : Tendsto model atTop (𝓝 (1/Real.sqrt (2*Real.pi))) := by
    have h := (hδ.pow 2).neg.div_const 2
    rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),neg_zero,zero_div] at h
    simpa only [model,Real.exp_zero,Function.comp_def] using
      ((Real.continuous_exp.tendsto 0).comp h).div_const (Real.sqrt (2*Real.pi))
  have hNorm := hClose.add hModel
  simp only [zero_add,sub_add_cancel] at hNorm
  have h := hNorm.mul hWidth
  rw [←div_eq_mul_inv] at h
  apply h.congr'
  filter_upwards [hComplexity,hx] with m hC hm
  have hv : 0 < euler Psi (x m) :=
    mul_pos hm.1.1 (Psi_deriv_pos_interior _ ⟨hm.1.1.le,hm.1.2⟩)
  have hpσ := Real.sqrt_pos.mpr (mul_pos hC.2.2 hv)
  change (σ m*cuspMass P _ p _ (x m))*((σ m)⁻¹/scale m) =
    cuspMass P _ p _ (x m)/scale m
  change 0 < σ m at hpσ
  rw [←mul_div_assoc,mul_comm (σ m),mul_assoc,mul_inv_cancel₀ hpσ.ne',mul_one]

end WP.V5.Stage1.CuspEndpoint
