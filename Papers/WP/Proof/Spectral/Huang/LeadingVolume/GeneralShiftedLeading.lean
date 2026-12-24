import Papers.WP.Proof.Spectral.Huang.LeadingVolume.LocalLeadingCoefficient
import Papers.WP.Proof.Volumes.VolumeRatiosGenus
import Papers.WP.Proof.Volumes.BoundaryVolumeStableUpper

/-! The actual inverse-genus coefficient of order zero for arbitrary
ordinary handle and cusp shifts. All factors are the original supplied
Weil–Petersson volumes. -/
noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.V5.Spectral.RetainedProof Filter Finset
open scoped Topology

theorem cuspVolume_eventually_ne_zero {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (n : ℕ) :
    ∀ᶠ g in atTop, cuspVolume G g n ≠ 0 := by
  filter_upwards [(fixed_cusp_step_tendsto G n).eventually_ne (by norm_num : (1 : ℝ) ≠ 0)] with g hg
  exact (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hg).2).2

/-- The actual handle ratio tends to one for every fixed marked count,
including zero. -/
theorem fixed_inverse_handle_step_tendsto {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (n : ℕ) :
    Tendsto (fun g : ℕ => cuspVolume G (g-1) (n+2) / cuspVolume G g n) atTop (𝓝 1) := by
  let l (g : ℕ) := (n : ℝ)/(g : ℝ)
  have hL : Tendsto l atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hAbs : Tendsto (fun g => |Real.log (profileB (l g))|) atTop (𝓝 0) := by
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall fun _ => abs_nonneg _
    · exact Filter.Eventually.of_forall fun g => by
        have hp : 0 ≤ l g := by dsimp [l]; positivity
        simpa only [profileB_zero_volume_ratios,Real.log_one,sub_zero,min_eq_right hp,add_zero,
          div_one,abs_of_nonneg hp] using Analysis.volume_profile_B_log_comparison (l g) 0 hp le_rfl
    · simpa only [mul_zero] using hL.const_mul 4
  have hlog : Tendsto (fun g => Real.log (profileB (l g))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hAbs ε hε] with g hg
    simpa only [Real.dist_eq,sub_zero,abs_abs] using hg
  have hB : Tendsto (fun g => profileB (l g)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.continuousAt.tendsto).comp hlog
    simp only [Function.comp_def,Real.exp_zero] at h
    apply h.congr'
    apply Filter.Eventually.of_forall
    intro g
    exact Real.exp_log (Analysis.volume_profile_B_pos (l g) (by dsimp [l]; positivity))
  let a (g : ℕ) := (cuspVolume G g n / cuspVolume G (g-1) (n+2)) / profileB (l g)
  have hA : Tendsto a atTop (𝓝 1) := by
    obtain ⟨C,hC,K,hK⟩ := volume_ratios_genus_all_cusps P
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop (max K 3),
      (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with g hg he
    have hgK : K ≤ g := le_trans (le_max_left _ _) hg
    have hs : Stable g n := by unfold Stable; omega
    have hs' : Stable (g-1) (n+2) := by unfold Stable; omega
    have hd := hK g hgK n
    change dist (a g) (1:ℝ) < ε
    rw [Real.dist_eq]
    change |(cuspVolume G g n / cuspVolume G (g-1) (n+2)) / profileB (l g) - 1| < ε
    rw [Geometry.cuspVolume_eq_volumeModel P G _ _ hs,Geometry.cuspVolume_eq_volumeModel P G _ _ hs']
    exact hd.trans_lt he
  have hBase : Tendsto (fun g : ℕ => cuspVolume G g n / cuspVolume G (g-1) (n+2)) atTop (𝓝 1) := by
    have h := hA.mul hB
    rw [mul_one] at h
    apply h.congr'
    apply Filter.Eventually.of_forall
    intro g
    exact div_mul_cancel₀ _ (Analysis.volume_profile_B_pos (l g) (by dsimp [l]; positivity)).ne'
  simpa only [inv_one,inv_div] using hBase.inv₀ (by norm_num : (1:ℝ) ≠ 0)

/-- A finite sequence of actual handle removals has leading scalar one. -/
theorem fixed_inverse_handle_shift_tendsto {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H n : ℕ) :
    Tendsto (fun g : ℕ => cuspVolume G (g-H) (n + 2 * H) / cuspVolume G g n) atTop (𝓝 1) := by
  induction H generalizing n with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [cuspVolume_eventually_ne_zero G n] with g hg
    simp [hg]
  | succ H ih =>
    have hPred : Tendsto (fun g : ℕ => g-1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun m => ⟨m+1,by intro g hg; omega⟩
    have hShift := (ih (n+2)).comp hPred
    have h := hShift.mul (fixed_inverse_handle_step_tendsto G n)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hPred.eventually (cuspVolume_eventually_ne_zero G (n+2))] with g hg
    change ((cuspVolume G ((g-1)-H) ((n+2)+2*H) / cuspVolume G (g-1) (n+2)) *
      (cuspVolume G (g-1) (n+2) / cuspVolume G g n)) =
        cuspVolume G (g-(H+1)) (n+2*(H+1)) / cuspVolume G g n
    rw [show (g-1)-H = g-(H+1) by omega,show n+2+2*H = n+2*(H+1) by omega]
    exact div_mul_div_cancel₀ hg

/-- A finite removal of marked cusps has leading scalar one after the
literal fixed-genus normalization. -/
theorem fixed_inverse_cusp_shift_tendsto {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (p δ : ℕ) :
    Tendsto (fun g : ℕ => (8*Real.pi^2*(g:ℝ))^δ * cuspVolume G g p /
      cuspVolume G g (p+δ)) atTop (𝓝 1) := by
  induction δ with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [cuspVolume_eventually_ne_zero G p] with g hg
    simp [hg]
  | succ δ ih =>
    have h := ih.mul (fixed_inverse_cusp_step_tendsto G (p+δ))
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [cuspVolume_eventually_ne_zero G (p+δ)] with g hg
    rw [show p+δ+1 = p+(δ+1) by omega,pow_succ]
    field_simp [hg]
    ring

private theorem genus_shift_scale_tendsto (H : ℕ) :
    Tendsto (fun g : ℕ => (g:ℝ)/((g-H:ℕ):ℝ)) atTop (𝓝 1) := by
  have ht : Tendsto (fun g : ℕ => 1-(H:ℝ)/(g:ℝ)) atTop (𝓝 1) := by
    have hOne : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero] using hOne.sub (tendsto_const_div_atTop_nhds_zero_nat (H:ℝ))
  have hh := ht.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  rw [inv_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (H+1)] with g hg
  have hG : (g:ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hGH : (g : ℝ)-(H : ℝ) ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast (show H < g by omega)))
  rw [Nat.cast_sub (by omega)]
  field_simp [hG,hGH]

/-- The original normalized shifted volume tends to its actual product
of length factors for arbitrary fixed handle loss and deficit. -/
theorem local_shifted_leading_ratio_tendsto {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (n H δ z ℓ : ℕ) (x : Fin ℓ → ℝ)
    (hp : 1 ≤ z + ℓ) (hDim : z + ℓ + δ = n + 2 * H) (hx : ∀ i, 0 ≤ x i) :
    Tendsto (fun g : ℕ => (8*Real.pi^2)^δ*(g:ℝ)^δ * localShiftedRatio G n H z ℓ x g)
      atTop (𝓝 (∏ i, boundaryFactor 0 (x i))) := by
  let p := z + ℓ
  let L := carrierBoundaryLengths z x
  have hL : ∀ i, 0 ≤ L i := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [L,carrierBoundaryLengths]
    · intro j
      simpa [L,carrierBoundaryLengths] using hx j
  have hPred : Tendsto (fun g : ℕ => g-H) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨m+H,by intro g hg; omega⟩
  have hBoundary := (fixed_boundary_profile_tendsto G p hp L hL).comp hPred
  have hP : (∏ i, boundaryFactor 0 (L i)) = ∏ i, boundaryFactor 0 (x i) :=
    carrier_boundary_profile_product z ℓ x
  rw [hP] at hBoundary
  have hCusp := (fixed_inverse_cusp_shift_tendsto G p δ).comp hPred
  have h := (((fixed_inverse_handle_shift_tendsto G H n).mul hCusp).mul
    ((genus_shift_scale_tendsto H).pow δ)).mul hBoundary
  simp only [one_mul,one_pow,mul_one] at h
  apply h.congr'
  filter_upwards [hPred.eventually (cuspVolume_eventually_ne_zero G p),
    hPred.eventually (cuspVolume_eventually_ne_zero G (n + 2 * H)),
    cuspVolume_eventually_ne_zero G n,eventually_ge_atTop (H+1)] with g hVp hVn hDen hg
  have hgH : ((g-H:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show g-H ≠ 0 by omega)
  change
    (cuspVolume G (g-H) (n + 2 * H)/cuspVolume G g n *
      ((8*Real.pi^2*((g-H:ℕ):ℝ))^δ*cuspVolume G (g-H) p/cuspVolume G (g-H) (p+δ)) *
        ((g:ℝ)/((g-H:ℕ):ℝ))^δ) *
      (wpVolume G (g-H) p L / cuspVolume G (g-H) p) =
        (8*Real.pi^2)^δ*(g:ℝ)^δ * localShiftedRatio G n H z ℓ x g
  unfold localShiftedRatio
  change p+δ = n + 2 * H at hDim
  rw [hDim,mul_pow,div_pow]
  change cuspVolume G (g-H) p ≠ 0 at hVp
  change cuspVolume G (g-H) (n + 2 * H) ≠ 0 at hVn
  change _ = (8*Real.pi^2)^δ*(g:ℝ)^δ*(wpVolume G (g-H) p L/cuspVolume G g n)
  field_simp [hVp,hVn,hDen,hgH]

/-- The order-zero coefficient is the product profile for every original
shift, since the coefficients are the literal inverse-genus limits. -/
theorem local_shifted_leading_coefficient {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (n H δ z ℓ : ℕ) (x : Fin ℓ → ℝ)
    (hp : 1 ≤ z + ℓ) (hDim : z + ℓ + δ = n + 2 * H) (hx : ∀ i, 0 ≤ x i) :
    localShiftedCoefficient G n H δ z ℓ x 0 = ∏ i, boundaryFactor 0 (x i) := by
  unfold localShiftedCoefficient
  rw [inverse_limit_coefficient_zero]
  have h := (local_shifted_leading_ratio_tendsto G n H δ z ℓ x hp hDim hx).comp
    ((tendsto_add_atTop_nat H).comp (tendsto_add_atTop_nat 3))
  simpa only [Function.comp_def,Nat.add_right_comm] using h.limUnder_eq

/-- The exact printed order-zero majorant, with no further source
estimate and no assumption on the relative size of boundary lengths. -/
theorem local_shifted_leading_coefficient_bound {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (n H δ z ℓ : ℕ) (x : Fin ℓ → ℝ)
    (hp : 1 ≤ z + ℓ) (hDim : z + ℓ + δ = n + 2 * H) (hx : ∀ i, 0 ≤ x i) :
    |localShiftedCoefficient G n H δ z ℓ x 0| ≤ Real.exp ((∑ i, x i)/2) := by
  rw [local_shifted_leading_coefficient G n H δ z ℓ x hp hDim hx,
    abs_of_nonneg (prod_nonneg fun i _ => (one_le_boundaryFactor _ _).trans' zero_le_one)]
  exact boundaryFactor_zero_product_le_exp ℓ x hx

end WP.V5.Spectral.LeadingPantsVolumeProof
