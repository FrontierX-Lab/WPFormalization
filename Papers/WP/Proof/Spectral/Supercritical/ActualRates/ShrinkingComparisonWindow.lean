import Papers.WP.Proof.Spectral.Supercritical.ActualRates.WindowErrors

/-! The uniform coefficient in the actual shrinking-window comparison
of Section 17, derived from the original cutoffs. -/
noncomputable section
set_option autoImplicit false
open WP.RandomGeometry WP.V5.DenseGeometry
open Filter Set
open scoped _root_.Topology

namespace WP.V5.Stage1.SupercriticalActualRates

private abbrev shortLength (q C : ℝ) := (supercriticalCutoffs q C).1
private abbrev collarCircumference (q C : ℝ) := (supercriticalCutoffs q C).2.1
private abbrev branchCap (q C : ℝ) := (supercriticalCutoffs q C).2.2.1
private abbrev retentionThreshold (q C : ℝ) := (supercriticalCutoffs q C).2.2.2.2

/-- The exact Neumann gap threshold in (17.5). -/
def supercriticalPieceGap (q a : ℝ) : ℝ :=
  a * Real.rpow q (-1/10 : ℝ)^2 / Real.log (q+2)^2

/-- The square root of the mass coefficient in the actual M.2 comparison. -/
def supercriticalMassRoot (q a C Λ : ℝ) : ℝ :=
  let b := collarCircumference q C
  let K := branchCap q C
  let τ := retentionThreshold q C
  let γ := supercriticalPieceGap q a
  Real.sqrt ((1-52*Λ/γ)/(1+4*b)) -
    Real.sqrt ((2*K/τ+4*K*(20*Real.pi*K/(b*γ)))*Λ)

/-- The full energy coefficient in the actual M.2 comparison. -/
def supercriticalEnergyCoefficient (q a C : ℝ) : ℝ :=
  let b := collarCircumference q C
  let K := branchCap q C
  let τ := retentionThreshold q C
  let γ := supercriticalPieceGap q a
  (1+Real.sqrt (2*τ*(20*Real.pi*K/(b*γ))))^2

/-- The single upper-window multiplier in (17.6), evaluated at the largest
allowed threshold. -/
def supercriticalWindowDistortion (q a C t : ℝ) : ℝ :=
  supercriticalEnergyCoefficient q a C / (supercriticalMassRoot q a C (t/Real.sqrt q))^2

private lemma errors (a C t : ℝ) (ha : 0 < a) :
    Tendsto (fun q : ℝ => (t/Real.sqrt q)/supercriticalPieceGap q a) atTop (𝓝 0) ∧
    Tendsto (fun q : ℝ => branchCap q C*(t/Real.sqrt q)/retentionThreshold q C) atTop (𝓝 0) ∧
    Tendsto (fun q : ℝ => branchCap q C*
      (branchCap q C/(collarCircumference q C*supercriticalPieceGap q a))*(t/Real.sqrt q)) atTop (𝓝 0) ∧
    Tendsto (fun q : ℝ => retentionThreshold q C*
      (branchCap q C/(collarCircumference q C*supercriticalPieceGap q a))) atTop (𝓝 0) := by
  have h := shrinking_window_cutoff_errors a C t ha
  simp only [nhds_prod_eq] at h
  have h1 := h.fst
  have h2 := h.snd.fst
  have h3 := h.snd.snd.fst
  have h4 := h.snd.snd.snd
  exact ⟨h1,h2,h3,h4⟩

private lemma massRoot_limit (a C t : ℝ) (ha : 0 < a) :
    Tendsto (fun q : ℝ => supercriticalMassRoot q a C (t/Real.sqrt q)) atTop (𝓝 1) := by
  obtain ⟨h1,h2,h3,_⟩ := errors a C t ha
  have hb : Tendsto (fun q : ℝ => collarCircumference q C) atTop (𝓝 0) :=
    by
      apply (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/20)).congr'
      exact Eventually.of_forall (fun q => by
        change Real.rpow q (-(1/20:ℝ)) = Real.rpow q (-1/20:ℝ)
        rw [neg_div])
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (h1.const_mul 52)
  have hd := (tendsto_const_nhds (x:=(1:ℝ))).add (hb.const_mul 4)
  rw [mul_zero,sub_zero] at h
  rw [mul_zero,add_zero] at hd
  have he := h.div hd one_ne_zero
  rw [div_one] at he
  have hmain := Real.continuous_sqrt.continuousAt.tendsto.comp he
  rw [Real.sqrt_one] at hmain
  have hother := (h2.const_mul 2).add (h3.const_mul (80*Real.pi))
  rw [mul_zero,mul_zero,add_zero] at hother
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hother
  rw [Real.sqrt_zero] at hroot
  have hs := hmain.sub hroot
  rw [sub_zero] at hs
  apply hs.congr'
  refine Eventually.of_forall (fun q => ?_)
  unfold supercriticalMassRoot
  simp only [Function.comp_def,Pi.div_apply]
  congr 2 <;> ring

private lemma energyCoefficient_limit (a C t : ℝ) (ha : 0 < a) :
    Tendsto (fun q : ℝ => supercriticalEnergyCoefficient q a C) atTop (𝓝 1) := by
  have h4 := (errors a C t ha).2.2.2
  have h := h4.const_mul (40*Real.pi)
  rw [mul_zero] at h
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  rw [Real.sqrt_zero] at hs
  have he := ((tendsto_const_nhds (x:=(1:ℝ))).add hs).pow 2
  rw [add_zero,one_pow] at he
  apply he.congr'
  refine Eventually.of_forall (fun q => ?_)
  unfold supercriticalEnergyCoefficient
  simp only [Function.comp_def]
  congr 3
  ring

theorem supercritical_window_distortion_tendsto_one (a C t : ℝ) (ha : 0 < a) :
    Tendsto (fun q : ℝ => supercriticalWindowDistortion q a C t) atTop (𝓝 1) := by
  have h := (energyCoefficient_limit a C t ha).div ((massRoot_limit a C t ha).pow 2)
    (by norm_num : (1:ℝ)^2 ≠ 0)
  rw [one_pow,div_one] at h
  exact h.congr' (Eventually.of_forall (fun _ => rfl))

/-- The exact source cutoffs make both actual M.2 comparisons valid over
the entire window with one common upper multiplier. -/
theorem supercritical_comparison_window (a C t : ℝ) (ha : 0 < a) (hC : 0 < C)
    (ht : 0 ≤ t) :
    ∀ᶠ q : ℝ in atTop,
      let (δ,b,K,R,_τ) := supercriticalCutoffs q C
      let γ := supercriticalPieceGap q a
      0 < q ∧ 0 < b ∧ b ≤ (2*Real.exp 1)⁻¹ ∧ δ ≤ b/4 ∧ δ < 2*Real.arsinh 1 ∧
      0 < R ∧ 0 ≤ K ∧ γ ∈ Ioc 0 1 ∧ 1 ≤ supercriticalWindowDistortion q a C t ∧
      ∀ Λ ∈ Icc 0 (t/Real.sqrt q),
        Λ < 1/4 ∧ 52*Λ ≤ γ ∧ 0 < supercriticalMassRoot q a C Λ ∧
        supercriticalEnergyCoefficient q a C / (supercriticalMassRoot q a C Λ)^2 ≤
          supercriticalWindowDistortion q a C t := by
  have hb : Tendsto (fun q : ℝ => collarCircumference q C) atTop (𝓝 0) :=
    by
      apply (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/20)).congr'
      exact Eventually.of_forall (fun q => by
        change Real.rpow q (-(1/20:ℝ)) = Real.rpow q (-1/20:ℝ)
        rw [neg_div])
  have hδ : Tendsto (fun q : ℝ => shortLength q C) atTop (𝓝 0) :=
    by
      apply (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).congr'
      exact Eventually.of_forall (fun q => by
        change Real.rpow q (-(1/10:ℝ)) = Real.rpow q (-1/10:ℝ)
        rw [neg_div])
  have hLog : Tendsto (fun q : ℝ => Real.log (q+2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 2 tendsto_id)
  have hγ : Tendsto (fun q : ℝ => supercriticalPieceGap q a) atTop (𝓝 0) := by
    have hl := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hLog)
    have h := ((hδ.pow 2).mul (tendsto_inv_atTop_zero.comp hl)).const_mul a
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero] at h
    apply h.congr'
    exact Eventually.of_forall (fun q => by
      change a*(shortLength q C^2*(Real.log (q+2)^2)⁻¹) = supercriticalPieceGap q a
      unfold supercriticalPieceGap
      rw [div_eq_mul_inv,mul_assoc]
      rfl)
  have hMax : Tendsto (fun q : ℝ => t/Real.sqrt q) atTop (𝓝 0) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul t
  have h52 := (errors a C t ha).1.const_mul 52
  rw [mul_zero] at h52
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    hb.eventually (eventually_lt_nhds (show (0:ℝ) < min (1/4) ((2*Real.exp 1)⁻¹) by positivity)),
    hδ.eventually (eventually_lt_nhds (mul_pos (by norm_num : (0:ℝ) < 2)
      (Real.arsinh_pos_iff.mpr zero_lt_one))),
    hγ.eventually (eventually_lt_nhds zero_lt_one),
    hMax.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/4)),
    h52.eventually (eventually_lt_nhds zero_lt_one),
    (massRoot_limit a C t ha).eventually (eventually_gt_nhds zero_lt_one)]
    with q hq hbC hδC hγC hΛC hΛγ hRoot
  let b := collarCircumference q C
  let K := branchCap q C
  let τ := retentionThreshold q C
  let γ := supercriticalPieceGap q a
  let Λmax := t/Real.sqrt q
  have hq₀ : 0 < q := by linarith
  have hlog : 0 < Real.log (q+2) := Real.log_pos (by linarith)
  have hb₀ : 0 < b := Real.rpow_pos_of_pos hq₀ _
  have hK : 0 ≤ K := mul_nonneg hC.le hlog.le
  have hτ : 0 < τ := div_pos (Real.rpow_pos_of_pos hq₀ _) (Real.sqrt_pos.mpr hq₀)
  have hγ₀ : 0 < γ := by
    unfold γ supercriticalPieceGap
    exact div_pos (mul_pos ha (sq_pos_of_pos (Real.rpow_pos_of_pos hq₀ _))) (sq_pos_of_pos hlog)
  have hδb : shortLength q C = b^2 := by
    change q^(-1/10:ℝ) = (q^(-1/20:ℝ))^2
    rw [← Real.rpow_mul_natCast hq₀.le]
    congr 1
    norm_num
  have hbtrim : shortLength q C ≤ b/4 := by
    rw [hδb,pow_two]
    exact (mul_le_mul_of_nonneg_left ((lt_min_iff.mp hbC).1.le : b ≤ 1/4) hb₀.le).trans_eq (by ring)
  have hZ : 0 ≤ Λmax := div_nonneg ht (Real.sqrt_nonneg _)
  have hM : supercriticalMassRoot q a C Λmax ≤ 1 := by
    unfold supercriticalMassRoot
    dsimp only
    refine (sub_le_self _ (Real.sqrt_nonneg _)).trans ?_
    apply (Real.sqrt_le_left zero_le_one).mpr
    rw [one_pow]
    exact (div_le_one (by dsimp [b] at hb₀ ⊢; positivity)).mpr (by
      have hh : 0 ≤ 52*Λmax/γ := div_nonneg (mul_nonneg (by norm_num) hZ) hγ₀.le
      dsimp only [Λmax,γ,b] at hh hb₀
      linarith)
  have hE : 1 ≤ supercriticalEnergyCoefficient q a C := by
    unfold supercriticalEnergyCoefficient
    dsimp only
    exact one_le_pow₀ (by linarith [Real.sqrt_nonneg (2*τ*(20*Real.pi*K/(b*γ)))])
  have hDist : 1 ≤ supercriticalWindowDistortion q a C t := by
    apply (le_div_iff₀ (sq_pos_of_pos hRoot)).mpr
    rw [one_mul]
    exact (by simpa only [one_pow] using pow_le_pow_left₀ hRoot.le hM 2 :
      (supercriticalMassRoot q a C Λmax)^2 ≤ 1).trans hE
  refine ⟨hq₀,hb₀,(lt_min_iff.mp hbC).2.le,hbtrim,hδC,Real.rpow_pos_of_pos hq₀ _,
    hK,⟨hγ₀,hγC.le⟩,hDist,?_⟩
  intro Λ hΛ
  have hΛγ' : 52*Λ ≤ γ := by
    have hBase : 52*Λmax ≤ γ :=
      (div_le_one hγ₀).mp (by simpa only [mul_div_assoc] using hΛγ.le)
    exact (mul_le_mul_of_nonneg_left hΛ.2 (by norm_num)).trans hBase
  have hR : supercriticalMassRoot q a C Λmax ≤ supercriticalMassRoot q a C Λ := by
    unfold supercriticalMassRoot
    dsimp only
    apply sub_le_sub
    · apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_right _ (by dsimp [b] at hb₀ ⊢; positivity)
      apply sub_le_sub_left
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ.2 (by norm_num)) hγ₀.le
    · apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left hΛ.2
      have h : 0 ≤ K/(b*γ) := div_nonneg hK (mul_nonneg hb₀.le hγ₀.le)
      dsimp only [K,b,γ,τ] at h hK hb₀ hγ₀ hτ
      positivity
  have hRpos := hRoot.trans_le hR
  refine ⟨hΛ.2.trans_lt hΛC,hΛγ',hRpos,?_⟩
  exact div_le_div_of_nonneg_left ((zero_le_one : (0:ℝ) ≤ 1).trans hE)
    (sq_pos_of_pos hRoot) (pow_le_pow_left₀ hRoot.le hR 2)

end WP.V5.Stage1.SupercriticalActualRates
