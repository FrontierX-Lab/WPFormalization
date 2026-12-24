import Papers.WP.Proof.RandomGeometry.V5Dense.DensePhysicalWaist

/-! The exact deterministic cutoff scales in (P.2), before sampling a cap. -/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology

namespace WP.V5.DenseGeometry
open WP WP.Analysis WP.RandomGeometry
open WP.V5.DenseScales WP.V5.DenseShifts WP.V5.DenseCapCount

private theorem log_fourth_le_genus_eventually :
    ∀ᶠ g : ℕ in atTop, (Real.log (g:ℝ))^4 ≤ (g:ℝ) := by
  have hCast : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hCast
  have hExp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hlog
  filter_upwards [hExp.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℕ)]
    with g he hg
  have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  change (Real.log (g:ℝ))^4*Real.exp (-(Real.log (g:ℝ))) < 1 at he
  rw [Real.exp_neg,Real.exp_log hgR,← div_eq_mul_inv] at he
  exact (div_lt_one hgR).mp he |>.le

private theorem subcubic_cutoff_K_ge_genus (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n) :
    ∀ᶠ g : ℕ in atTop, (g:ℝ) ≤ (denseCollapseCutoffs P g (n g)).1 := by
  have hScale := (actual_epsilon_cusp_genus_ratio n hn).eventually_lt_const (by norm_num : (5/2:ℝ)<3)
  filter_upwards [hScale,hCollapse.eventually_ge_atTop 3,log_fourth_le_genus_eventually,
    eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
    with g he₀ hEdge hlog hg hng
  let e := denseEpsilon g (n g)
  have he : 0 < e := (dense_parameters_positive P g (n g) hg hng).2.1
  have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
  have hN : 0 < (n g:ℝ) := by exact_mod_cast (show 0<n g by omega)
  have harea : e*(n g:ℝ) ≤ 3*(g:ℝ) := (div_le_iff₀ hgR).mp he₀.le
  have hCollapse' : 3*(g:ℝ)^3 ≤ (n g:ℝ)*Real.log (g:ℝ)^4 :=
    (le_div_iff₀ (pow_pos hgR 3)).mp hEdge
  have hN' : 3*(g:ℝ)^2 ≤ (n g:ℝ) := by
    apply le_of_mul_le_mul_right _ hgR
    calc
      _ = 3*(g:ℝ)^3 := by ring
      _ ≤ _ := hCollapse'
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hN.le
  change (g:ℝ) ≤ e⁻¹
  rw [← one_div]
  apply (le_div_iff₀ he).mpr
  have h := (mul_le_mul_of_nonneg_left hN' he.le).trans harea
  apply le_of_mul_le_mul_right _ (show 0 < 3*(g:ℝ) by positivity)
  convert h using 1 <;> ring

/-- At the original deterministic cutoff lengths in (P.2), the waist
vanishes while its product with log K diverges. The height is chosen
before sampling and also gives the actual vanishing opening loss. -/
theorem subcubic_collapse_cutoff_scales (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0)) (b : ℝ) :
    let K := fun g => (denseCollapseCutoffs P g (n g)).1
    let L := fun g => (denseCollapseCutoffs P g (n g)).2.1
    let H := fun g => (denseCollapseCutoffs P g (n g)).2.2
    Tendsto K atTop atTop ∧ Tendsto L atTop (𝓝 0) ∧
      Tendsto (fun g => L g * Real.log (K g)) atTop atTop ∧
      Tendsto H atTop atTop ∧ Tendsto (fun g => L g*(H g+2+b⁻¹)) atTop (𝓝 0) := by
  dsimp only
  let K := fun g => (denseCollapseCutoffs P g (n g)).1
  let L := fun g => (denseCollapseCutoffs P g (n g)).2.1
  let H := fun g => (denseCollapseCutoffs P g (n g)).2.2
  change Tendsto K atTop atTop ∧ Tendsto L atTop (𝓝 0) ∧
      Tendsto (fun g => L g*Real.log (K g)) atTop atTop ∧
      Tendsto H atTop atTop ∧ Tendsto (fun g => L g*(H g+2+b⁻¹)) atTop (𝓝 0)
  have hNat : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hk := subcubic_cutoff_K_ge_genus P n hn hCollapse
  have hK := tendsto_atTop_mono' atTop hk hNat
  have hL : Tendsto L atTop (𝓝 0) := by
    apply (subcubic_physical_waist_zero P n hn hsub 1 1).congr'
    exact Eventually.of_forall fun g => by
      simp only [L,denseCollapseCutoffs,one_mul,div_eq_mul_inv,mul_inv_rev,mul_comm]
  have hPos : ∀ᶠ g in atTop, 0 < L g := by
    filter_upwards [eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hng
    have hp := dense_parameters_positive P g (n g) hg hng
    exact div_pos (inv_pos.mpr hp.2.1) hp.2.2.2.2
  let D := (5/2 : ℝ)^3*(xCritical/(4*physicalP)*Real.sqrt (2/(criticalB*xCritical)))^2
  have hD : 0 < D := by dsimp [D,physicalP]; positivity [critical_x_pos,criticalB_pos]
  have hNorm := (normalized_epsilonS_fourth P n hn).inv₀ hD.ne'
  have hF := hNorm.pos_mul_atTop (inv_pos.mpr hD) hCollapse
  have hFour : Tendsto (fun g => (L g*Real.log (g:ℝ))^4) atTop atTop := by
    apply hF.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g hg hng
    have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
    have hnr : (0:ℝ)<n g := by exact_mod_cast (show 0<n g by omega)
    have hp := dense_parameters_positive P g (n g) hg hng
    simp only [L,denseCollapseCutoffs]
    field_simp [hgR.ne',hnr.ne',hp.2.1.ne',hp.2.2.2.2.ne']
  have hRoot := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hFour)
  have hLog : Tendsto (fun g => L g*Real.log (g:ℝ)) atTop atTop := by
    apply hRoot.congr'
    filter_upwards [hPos,eventually_ge_atTop (1:ℕ)] with g hp hg
    have hgR : (1:ℝ)≤g := by exact_mod_cast hg
    have hz := mul_nonneg hp.le (Real.log_nonneg hgR)
    change Real.sqrt (Real.sqrt ((L g*Real.log (g:ℝ))^4)) = _
    rw [show (L g*Real.log (g:ℝ))^4=((L g*Real.log (g:ℝ))^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hz]
  have hMain : Tendsto (fun g => L g*Real.log (K g)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hLog
    filter_upwards [hk,hPos,eventually_ge_atTop (1:ℕ)] with g hkg hp hg
    have hgR : (0:ℝ)<g := by exact_mod_cast (show 0<g by omega)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hgR hkg) hp.le
  have hSQ := Real.continuous_sqrt.continuousAt.tendsto.comp hL
  rw [Real.sqrt_zero] at hSQ
  have hSQR : Tendsto (fun g => Real.sqrt (L g)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hSQ,?_⟩
    filter_upwards [hPos] with g hp
    exact Real.sqrt_pos.mpr hp
  have hH : Tendsto H atTop atTop := by
    apply (tendsto_inv_nhdsGT_zero.comp hSQR).congr'
    filter_upwards [hPos] with g hg
    change (Real.sqrt (L g))⁻¹ = L g ^ (-1/2 : ℝ)
    rw [Real.sqrt_eq_rpow,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hg.le]
  have hLoss := hSQ.add (hL.mul_const (2+b⁻¹))
  simp only [zero_mul,add_zero] at hLoss
  refine ⟨hK,hL,hMain,hH,hLoss.congr' ?_⟩
  filter_upwards [hPos] with g hg
  have hs : 0 < Real.sqrt (L g) := Real.sqrt_pos.mpr hg
  have hH' : H g = (Real.sqrt (L g))⁻¹ := by
    change L g ^ (-1/2 : ℝ) = _
    rw [Real.sqrt_eq_rpow,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hg.le]
  have hID : Real.sqrt (L g) = L g*(Real.sqrt (L g))⁻¹ := by
    calc
      _ = (Real.sqrt (L g))^2*(Real.sqrt (L g))⁻¹ := by field_simp [hs.ne']
      _ = _ := congrArg (fun y : ℝ => y*(Real.sqrt (L g))⁻¹) (Real.sq_sqrt hg.le)
  change Real.sqrt (L g)+L g*(2+b⁻¹)=L g*(H g+2+b⁻¹)
  conv_lhs => rw [hID]
  rw [hH']
  ring


/-- The error combination in the subcubic centered min–max step of P.2
vanishes at the exact paper schedule. -/
theorem subcubic_collapse_normalized_opening_energy (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0)) (b : ℝ) :
    Tendsto (fun g =>
      let (K,L,H) := denseCollapseCutoffs P g (n g)
      (L * Real.log K)⁻¹ + L*(H+2+b⁻¹)) atTop (𝓝 0) := by
  obtain ⟨_,_,hLog,_,hLoss⟩ := subcubic_collapse_cutoff_scales P n hn hCollapse hsub b
  have h := hLog.inv_tendsto_atTop.add hLoss
  rw [zero_add] at h
  exact h

end WP.V5.DenseGeometry
