import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderH1Completion
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderGluingPairings
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderJunctionTrace
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CompactCylinderFTC
import Mathlib.Tactic.LinearCombination

/-! Matching endpoint traces cancel the radial boundary term of the original weak gradient. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Function
open scoped ContDiff ENNReal Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private theorem compact_smooth_strip_pairings {a b : ℝ} (hab : a ≤ b)
    (u : Plane → ℂ) (hu : ContDiff ℝ 1 u) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    ((∫ p in openCylinder a b, u p * (testX φ p : ℂ)) +
      ∫ p in openCylinder a b, cylinderDX u p * (φ p : ℂ)) =
      (∫ θ : ℝ, u (b, θ) * (φ (b, θ) : ℂ) - u (a, θ) * (φ (a, θ) : ℂ)) ∧
    ((∫ p in openCylinder a b, u p * (testY φ p : ℂ)) +
      ∫ p in openCylinder a b, cylinderDY u p * (φ p : ℂ)) = 0 := by
  let w (p : Plane) := u p * (φ p : ℂ)
  let ψ (p : Plane) : ℂ := φ p
  have hψ : ContDiff ℝ 1 ψ := Complex.ofRealCLM.contDiff.comp (hφ.of_le (by simp))
  have hw : ContDiff ℝ 1 w := hu.mul hψ
  have hψc : HasCompactSupport ψ := hc.comp_left Complex.ofReal_zero
  have hword : HasCompactSupport w := hψc.mul_left
  have hProd (p v : Plane) :
      fderiv ℝ w p v = u p * (fderiv ℝ φ p v : ℂ) + fderiv ℝ u p v * ψ p := by
    have hu' := (hu.differentiable one_ne_zero p).hasFDerivAt
    have hφ' := (hφ.differentiable (by simp) p).hasFDerivAt
    have hψ' : HasFDerivAt ψ (Complex.ofRealCLM.comp (fderiv ℝ φ p)) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p hφ'
    have h := (hu'.mul hψ').fderiv
    change fderiv ℝ w p = _ at h
    rw [h]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    ring
  have hFirst (v : Plane) : Integrable (fun p => u p * (fderiv ℝ φ p v : ℂ)) volume := by
    have hg := Complex.ofRealCLM.continuous.comp
      ((hφ.continuous_fderiv (by simp)).clm_apply (continuous_const : Continuous (fun _ : Plane => v)))
    have hs := (hc.fderiv_apply ℝ v).comp_left Complex.ofReal_zero
    exact (hu.continuous.mul hg).integrable_of_hasCompactSupport hs.mul_left
  have hSecond (v : Plane) : Integrable (fun p => fderiv ℝ u p v * ψ p) volume :=
    (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hψ.continuous)
      |>.integrable_of_hasCompactSupport hψc.mul_left
  have hX := compact_smooth_cylinder_radial_FTC hab w hw hword
  have hY := compact_smooth_cylinder_angular_FTC a b w hw hword
  simp only [cylinderDX, cylinderDY, hProd] at hX hY
  rw [integral_add ((hFirst (1,0)).restrict) ((hSecond (1,0)).restrict)] at hX
  rw [integral_add ((hFirst (0,1)).restrict) ((hSecond (0,1)).restrict)] at hY
  exact ⟨hX,hY⟩

private theorem h1_smooth_test_pairing_limits {a b : ℝ} {u : ℕ → Plane → ℂ}
    {f gx gy : Plane → ℂ} (hs : smoothCylinderSequence u)
    (hH1 : cylinderH1Converges a b u f gx gy)
    (hfp : cylinderPeriodic f) (hxp : cylinderPeriodic gx) (hyp : cylinderPeriodic gy)
    (hf : MemLp f 2 (cylinderMeasure a b)) (hx : MemLp gx 2 (cylinderMeasure a b))
    (hy : MemLp gy 2 (cylinderMeasure a b)) (φ : Plane → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun n => (∫ p in openCylinder a b, u n p * (testX φ p : ℂ)) +
      ∫ p in openCylinder a b, cylinderDX (u n) p * (φ p : ℂ)) atTop
      (𝓝 ((∫ p in openCylinder a b, f p * (testX φ p : ℂ)) +
        ∫ p in openCylinder a b, gx p * (φ p : ℂ))) ∧
    Tendsto (fun n => (∫ p in openCylinder a b, u n p * (testY φ p : ℂ)) +
      ∫ p in openCylinder a b, cylinderDY (u n) p * (φ p : ℂ)) atTop
      (𝓝 ((∫ p in openCylinder a b, f p * (testY φ p : ℂ)) +
        ∫ p in openCylinder a b, gy p * (φ p : ℂ))) := by
  let μ := cylinderMeasure a b
  have h0 : Tendsto (fun n => eLpNorm (u n - f) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH1 (fun _ => bot_le)
      (fun _ => le_trans (le_add_right le_rfl) (le_add_right le_rfl))
  have h1 : Tendsto (fun n => eLpNorm (cylinderDX (u n) - gx) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH1 (fun _ => bot_le)
      (fun _ => le_trans (le_add_left le_rfl) (le_add_right le_rfl))
  have h2 : Tendsto (fun n => eLpNorm (cylinderDY (u n) - gy) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH1 (fun _ => bot_le)
      (fun _ => le_add_left le_rfl)
  have hU (n : ℕ) := continuous_memLp_modeCell a b (u n) (hs n).1.continuous
  have hD (v : Plane) (n : ℕ) := continuous_memLp_modeCell a b (fun p => fderiv ℝ (u n) p v)
    (((hs n).1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hψ (v : Plane) : Continuous (fun p => fderiv ℝ φ p v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hUtest (v : Plane) := periodic_strip_test_pairing_tendsto (fun n => (hs n).2)
    hfp hU hf h0 (hψ v) (hφc.fderiv_apply ℝ v)
  have hXT := periodic_strip_test_pairing_tendsto
    (fun n => (cylinder_periodic_directions (u n) (hs n).2).1) hxp (hD (1,0)) hx h1
    hφ.continuous hφc
  have hYT := periodic_strip_test_pairing_tendsto
    (fun n => (cylinder_periodic_directions (u n) (hs n).2).2) hyp (hD (0,1)) hy h2
    hφ.continuous hφc
  exact ⟨(hUtest (1,0)).add hXT, (hUtest (0,1)).add hYT⟩

theorem cylinder_weakGradient_glue {a c b : ℝ} (hac : a < c) (hcb : c < b)
    {fm gxm gym fp gxp gyp : Plane → ℂ} {lm rm lp rp : ℝ → ℂ}
    (hm : hasCylinderH1Traces a c fm gxm gym lm rm)
    (hp : hasCylinderH1Traces c b fp gxp gyp lp rp) (hmatch : rm =ᵐ[circleMeasure] lp) :
    WeakGradientOn (openCylinder a b) (cylinderGlue c fm fp)
      (cylinderGlue c gxm gxp) (cylinderGlue c gym gyp) := by
  obtain ⟨_, hfm, hxm, hym, hm0, hm1, hm2, _, _, um, hsm, hVm, _, htm⟩ := hm
  obtain ⟨_, hfp, hxp, hyp, hp0, hp1, hp2, _, _, up, hsp, hVp, htp, _⟩ := hp
  have hU : IsOpen (openCylinder a b) := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)
  have hLoc {f g : Plane → ℂ} (hf : cylinderPeriodic f) (hg : cylinderPeriodic g)
      (hL : MemLp f 2 (cylinderMeasure a c)) (hR : MemLp g 2 (cylinderMeasure c b)) :
      LocallyIntegrableOn (cylinderGlue c f g) (openCylinder a b) volume := by
    apply (locallyIntegrableOn_iff hU.isLocallyClosed).mpr
    intro K hKU hK
    exact WP.V5.Spectral.WeakL2Closed.compact_memLp_two_integrable K hK _
      (periodic_memLp_compact_strip hK hKU (cylinderGlue_periodic hf hg)
        (cylinderGlue_memLp_cell hac.le hcb.le hL hR))
  refine ⟨hLoc hfm hfp hm0 hp0, hLoc hxm hxp hm1 hp1, hLoc hym hyp hm2 hp2, ?_⟩
  intro φ hφ hφc hφS
  have hzL (θ : ℝ) : φ (a, θ) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl a) (hφS h).1)
  have hzR (θ : ℝ) : φ (b, θ) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl b) (hφS h).2)
  let jump (n : ℕ) (θ : ℝ) := um n (c, θ) - up n (c, θ)
  have hJump : Tendsto (fun n => eLpNorm (jump n) 2 circleMeasure) atTop (𝓝 0) := by
    let xm (n : ℕ) (θ : ℝ) := um n (c, θ) - rm θ
    let xp (n : ℕ) (θ : ℝ) := up n (c, θ) - lp θ
    have htPlus : Tendsto (fun n => eLpNorm (xp n) 2 circleMeasure) atTop (𝓝 0) := htp
    have hneg : Tendsto (fun n => eLpNorm (-xp n) 2 circleMeasure) atTop (𝓝 0) := by
      simpa only [eLpNorm_neg] using htPlus
    have hLim : Tendsto (fun n => eLpNorm (xm n) 2 circleMeasure + eLpNorm (-xp n) 2 circleMeasure)
        atTop (𝓝 0) := by simpa only [zero_add] using htm.add hneg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le)
    intro n
    have heq : jump n =ᵐ[circleMeasure] xm n + -xp n := by
      filter_upwards [hmatch] with θ hθ
      simp only [jump, xm, xp, Pi.add_apply, Pi.neg_apply, hθ]
      abel
    dsimp only
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_add_le (by norm_num)
  have hTrace := tendsto_cylinder_trace_pairing_zero
    (fun n => (((hsm n).1.continuous).sub (hsp n).1.continuous).comp
      (continuous_const.prodMk continuous_id))
    (fun n θ => by
      change jump n (θ + 1) = jump n θ
      unfold jump
      rw [(hsm n).2 c θ, (hsp n).2 c θ])
    hJump (hφ.continuous.comp (continuous_const.prodMk continuous_id))
    (hasCompactSupport_cylinder_angular_slice hφc c)
  obtain ⟨hXm,hYm⟩ := h1_smooth_test_pairing_limits hsm hVm hfm hxm hym hm0 hm1 hm2 φ hφ hφc
  obtain ⟨hXp,hYp⟩ := h1_smooth_test_pairing_limits hsp hVp hfp hxp hyp hp0 hp1 hp2 φ hφ hφc
  have hX : ((∫ p in openCylinder a c, fm p * (testX φ p : ℂ)) +
      ∫ p in openCylinder a c, gxm p * (φ p : ℂ)) +
      ((∫ p in openCylinder c b, fp p * (testX φ p : ℂ)) +
      ∫ p in openCylinder c b, gxp p * (φ p : ℂ)) = 0 := by
    apply tendsto_nhds_unique (hXm.add hXp) (hTrace.congr' ?_)
    filter_upwards with n
    have hl := (compact_smooth_strip_pairings hac.le (um n) (hsm n).1 φ hφ hφc).1
    have hr := (compact_smooth_strip_pairings hcb.le (up n) (hsp n).1 φ hφ hφc).1
    simp only [hzL, Complex.ofReal_zero, mul_zero, sub_zero] at hl
    simp only [hzR, Complex.ofReal_zero, mul_zero, zero_sub] at hr
    rw [hl, hr]
    have pairIntegrable (w : Plane → ℂ) (hw : Continuous w) :
        Integrable (fun θ : ℝ => w (c, θ) * (φ (c, θ) : ℂ)) := by
      have K := hasCompactSupport_cylinder_angular_slice hφc c
      have hC : Continuous (fun θ : ℝ => w (c, θ) * (φ (c, θ) : ℂ)) :=
        (hw.mul (Complex.ofRealCLM.continuous.comp hφ.continuous)).comp
          (continuous_const.prodMk continuous_id)
      exact hC.integrable_of_hasCompactSupport (K.comp_left Complex.ofReal_zero).mul_left
    change (∫ θ : ℝ, jump n θ * (φ (c, θ) : ℂ)) =
      (∫ θ : ℝ, um n (c, θ) * (φ (c, θ) : ℂ)) +
        (∫ θ : ℝ, -(up n (c, θ) * (φ (c, θ) : ℂ)))
    calc
      _ = ∫ θ : ℝ, um n (c, θ) * (φ (c, θ) : ℂ) + -(up n (c, θ) * (φ (c, θ) : ℂ)) := by
        exact integral_congr_ae (Eventually.of_forall fun θ => by
          simp only [jump, sub_eq_add_neg, add_mul, neg_mul])
      _ = _ := by
        simpa only [Pi.add_apply, Pi.neg_apply] using
          integral_add (pairIntegrable (um n) (hsm n).1.continuous)
            (pairIntegrable (up n) (hsp n).1.continuous).neg
  have hY : ((∫ p in openCylinder a c, fm p * (testY φ p : ℂ)) +
      ∫ p in openCylinder a c, gym p * (φ p : ℂ)) +
      ((∫ p in openCylinder c b, fp p * (testY φ p : ℂ)) +
      ∫ p in openCylinder c b, gyp p * (φ p : ℂ)) = 0 := by
    apply tendsto_nhds_unique (hYm.add hYp) (tendsto_const_nhds.congr' ?_)
    filter_upwards with n
    rw [(compact_smooth_strip_pairings hac.le (um n) (hsm n).1 φ hφ hφc).2,
      (compact_smooth_strip_pairings hcb.le (up n) (hsp n).1 φ hφ hφc).2, add_zero]
  constructor
  · have ht : Continuous (testX φ) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [cylinderGlue_integral_test hac.le hcb.le hfm hfp hm0 hp0 ht (hφc.fderiv_apply ℝ (1,0)),
      cylinderGlue_integral_test hac.le hcb.le hxm hxp hm1 hp1 hφ.continuous hφc]
    linear_combination hX
  · have ht : Continuous (testY φ) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [cylinderGlue_integral_test hac.le hcb.le hfm hfp hm0 hp0 ht (hφc.fderiv_apply ℝ (0,1)),
      cylinderGlue_integral_test hac.le hcb.le hym hyp hm2 hp2 hφ.continuous hφc]
    linear_combination hY

end WP.V5.Stage1.FermiCollar

namespace WP.V5.Stage1.FermiCollar.ApprovedClassical

open ClassicalTargets

theorem cylinder_h1_completion_gluing_native : CylinderH1CompletionAndGluingTarget :=
  ⟨smoothCylinderSequence_complete, fun _ _ _ hac hcb _ _ _ _ _ _ _ _ _ _ =>
    cylinder_weakGradient_glue hac hcb⟩

end WP.V5.Stage1.FermiCollar.ApprovedClassical
