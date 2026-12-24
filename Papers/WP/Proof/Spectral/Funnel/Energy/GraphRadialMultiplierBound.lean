import Papers.WP.Proof.Spectral.Funnel.Energy.CompactGraphRadialCutoff
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelMultiplierL2
import Papers.WP.Proof.Spectral.Funnel.Energy.FermiGraphEnergy
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelSlice
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelCutoffArea

/-! Bounded graph-norm localization by a fixed physical funnel multiplier.
The cutoff leaves the complete native cusp ends intact. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel ConvexDomain Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.CriticalTrials WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.MovingArea
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem radial_profile_derivatives_zero {χ : ℝ → ℝ} {r b : ℝ}
    (h : χ =ᶠ[𝓝 r] fun _ => b) :
    deriv χ r = 0 ∧ deriv (deriv χ) r = 0 := by
  exact ⟨by simpa only [deriv_const] using h.deriv.self_of_nhds,
    by simpa only [deriv_const, deriv_const'] using h.deriv.deriv.self_of_nhds⟩

/-- The actual cutoff multiplier is bounded in the source graph norm.
Only the first two derivatives of the fixed cutoff and one physical
buffer-annulus profile enter the bound. -/
theorem actual_compact_radial_graph_cutoff_bound
    (C : Set ℍ) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (hCover : (imageDomain Γ C)ᶜ ⊆ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (u d : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (huc : HasCompactSupport u) (hd : MemLp d 2 (OrbitSurface.area Γ))
    (hDiff : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = d (OrbitSurface.projection Γ z))
    (a₀ a b b₀ : ℝ) (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hab : a ≤ b) (hb : b ≤ b₀)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχBound : ∀ r, |χ r| ≤ 1)
    (hNear : ∀ r ≤ a, χ r = 1) (hFar : ∀ r ≥ b, χ r = 0)
    (M₁ M₂ : ℝ) (hM₁ : ∀ r, |deriv χ r| ≤ M₁) (hM₂ : ∀ r, |deriv (deriv χ) r| ≤ M₂)
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζa : ζ a₀ = 0) (hζb : ζ b₀ = 0)
    (K : ℝ) (hζbound : ∀ r ∈ Icc a₀ b₀, |ζ r| ≤ 1)
    (hDζbound : ∀ r ∈ Icc a₀ b₀, |deriv ζ r| ≤ K) (hζone : ∀ r ∈ Icc a b, ζ r = 1) :
    let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
    ∃ hw : ActualPDE.IsSmoothSquareIntegrable Γ w, HasCompactSupport w ∧
      ∃ dχ : ActualPDE.Surface Γ → ℂ, ∃ hdχ : MemLp dχ 2 (OrbitSurface.area Γ),
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ w z = dχ (OrbitSurface.projection Γ z)) ∧
        (hw.2.toLp w, hdχ.toLp dχ) ∈ ActualOperator.compactCorePairs Γ ∧
        ‖hdχ.toLp dχ‖ ^ 2 ≤
          (4*M₂^2 + 16*M₁^2*(1+4*K^2))*‖hu.2.toLp u‖^2 + (2+16*M₁^2)*‖hd.toLp d‖^2 := by
  dsimp only
  let μ := OrbitSurface.area Γ
  let T := actualFunnelRadialCutoff Γ γ hγ χ
  let w (x : ActualPDE.Surface Γ) := T x • u x
  let δ (x : ActualPDE.Surface Γ) := T x • d x
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  let Tout (a : ℝ) := OrbitSurface.projection Γ '' (e '' (Ici a ×ˢ Ico (0 : ℝ) 1))
  let Belt := OrbitSurface.projection Γ '' (e '' (Ioi a₀ ×ˢ Ico (0 : ℝ) 1))
  have ha' : 0 < a := ha₀.trans_le ha
  have hA₀ : a₀ ≤ b₀ := ha.trans (hab.trans hb)
  obtain ⟨hw, hwc, hSupp, dχ, hdχ, hDiffχ, hGraph⟩ :=
    actual_compact_graph_radial_cutoff Γ C hconv hInv o ho γ hγ hAxis hSide hinj u hu huc a ha' χ hχ hNear
  refine ⟨hw, hwc, dχ, hdχ, hDiffχ, hGraph, ?_⟩
  obtain ⟨hδ, hδNorm⟩ := actual_funnel_radial_multiplier_L2 Γ γ hγ χ hχ.continuous.measurable hχBound hinj d hd
  let f (x : ActualPDE.Surface Γ) := dχ x - δ x
  have hf : MemLp f 2 μ := hdχ.sub hδ
  have hTout : ∀ x ∉ Tout a, T x = 1 :=
    (actual_funnel_radial_multiplier_properties Γ γ hγ χ hχ.continuous.measurable hχBound hinj).2.2 a
      (fun r hr => hNear r hr.le)
  have hSupp' : tsupport (u - w) ⊆ Tout a₀ := by
    obtain ⟨t,ht⟩ := hSupp
    apply ht.trans
    apply (projection_fermi_closed_angle_subset Γ γ hγ (Icc a t)).trans
    exact image_mono (image_mono (prod_mono (fun r hr => ha.trans hr.1) (Subset.refl _)))
  have hOff (x : ActualPDE.Surface Γ) (hx : x ∉ Tout a₀) : f x = 0 := by
    have hTx : T x = 1 := hTout x (fun h => hx
      (image_mono (image_mono (prod_mono (Ici_subset_Ici.mpr ha) (Subset.refl _))) h))
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
    have he := positive_expression_off_support Γ (u-w) z (fun h => hx (hSupp' h))
    have h := positiveHyperbolicExpression_add Γ u ((-1:ℂ) • w) hu
      (smoothSquareIntegrable_smul Γ (-1) w hw) z
    rw [positiveHyperbolicExpression_smul Γ (-1) w hw z, hDiff z, hDiffχ z,
      neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    rw [h] at he
    simp only [f,δ,hTx,one_smul]
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm
  have hToutMeas : MeasurableSet (Tout a₀) := by
    have he : MeasurableSet (e '' (Ici a₀ ×ˢ Ico (0 : ℝ) 1)) :=
      e.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ici.prod measurableSet_Ico)
    exact he.image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn
      (hinj.mono (image_mono (prod_mono (fun r hr => ha₀.trans_le hr) (Subset.refl _))))
  have hFeq : (∫ x, ‖f x‖^2 ∂μ) = ∫ x in Belt, ‖f x‖^2 ∂μ := by
    rw [← setIntegral_congr_set (actual_fermi_closed_tail_ae_eq Γ γ hγ a₀),
      ← integral_indicator hToutMeas]
    congr 1
    funext x
    by_cases hx : x ∈ Tout a₀
    · simp only [indicator_of_mem hx]
    · simp [hx, hOff x hx]
  have hTCont : Continuous T := actual_funnel_radial_multiplier_continuous Γ C hconv hInv
    o ho γ hγ hAxis hSide hCover hinj a ha' χ hχ.continuous hχBound hNear
  have hDCont (u₀ d₀ : ActualPDE.Surface Γ → ℂ) (hu₀ : ActualPDE.IsSmoothSquareIntegrable Γ u₀)
      (h : ∀ z, ActualPDE.positiveHyperbolicExpression Γ u₀ z = d₀ (OrbitSurface.projection Γ z)) :
      Continuous d₀ := by
    apply (OrbitSurface.continuous_iff Γ d₀).mpr
    simpa only [Function.comp_def, ← h] using actual_positive_expression_continuous Γ u₀ hu₀.1
  have hFCont : Continuous f := (hDCont w dχ hw hDiffχ).sub (hTCont.smul (hDCont u d hu hDiff))
  let s := translationLength (γ : SL(2, ℝ))
  let A := conjugator γ hγ
  let V := complexConjugatedFermiPullback Γ u A s
  let F := complexConjugatedFermiPullback Γ f A s
  let v (m : ℤ) (r : ℝ) := Real.sqrt (s * Real.cosh r) • actualRadialCoefficient V m r
  let E (m : ℤ) := ∫ r in Ioi a₀, ‖Real.sqrt (s * Real.cosh r) • actualRadialCoefficient F m r‖^2
  let U (m : ℤ) := ∫ r in Ioi a₀, ‖v m r‖^2
  let D (m : ℤ) := ∫ r in a₀..b₀, ζ r ^ 2 * ‖deriv (v m) r‖^2
  let J (m : ℤ) (r : ℝ) := -deriv (deriv χ) r • v m r - (2*deriv χ r) • deriv (v m) r
  let U₂ := ∫ z, ‖u z‖^2 ∂μ
  let D₂ := ∫ z, ‖d z‖^2 ∂μ
  have hs : 0 < s := translationLength_pos _ hγ
  have hV := (actual_fermi_laplacian_expression Γ u hu A s hs).1
  have hinj' := hinj.mono (image_mono (prod_mono (Ioi_subset_Ioi ha₀.le) (Subset.refl _)))
  obtain ⟨hP, _⟩ := actual_fermi_tail_squared_norm_parseval_integrable Γ f hf γ hγ a₀ hinj'
    (continuous_actual_fermi_pullback Γ f hFCont γ hγ)
  obtain ⟨hU, hUInt⟩ := actual_fermi_tail_squared_norm_parseval_integrable Γ u hu.2 γ hγ a₀ hinj' hV.continuous
  have hD := actual_fermi_graph_derivative_estimate Γ u d hu hd hDiff γ hγ a₀ b₀ hA₀ hinj' ζ hζ hζa hζb K
    hζbound hDζbound
  have hC₂ : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hχ' : ContDiff ℝ 1 (deriv χ) := by
    rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_deriv] at hC₂
    exact hC₂.2.2
  have hJ0 (m : ℤ) (r : ℝ) (hr : r ∉ Icc a b) : J m r = 0 := by
    have h : r < a ∨ b < r := by
      contrapose! hr
      exact ⟨hr.1,hr.2⟩
    rcases h with hl | hr
    · have hL : ∀ᶠ x in 𝓝 r, x < a := Iio_mem_nhds hl
      have hG : χ =ᶠ[𝓝 r] fun _ => (1 : ℝ) := hL.mono fun x hx => hNear x hx.le
      obtain ⟨he₁,he₂⟩ := radial_profile_derivatives_zero hG
      simp [J,he₁,he₂]
    · have hL : ∀ᶠ x in 𝓝 r, b < x := Ioi_mem_nhds hr
      have hG : χ =ᶠ[𝓝 r] fun _ => (0 : ℝ) := hL.mono fun x hx => hFar x hx.le
      obtain ⟨he₁,he₂⟩ := radial_profile_derivatives_zero hG
      simp [J,he₁,he₂]
  have hJCont (m : ℤ) : Continuous (J m) := by
    have hC := conjugated_mode_contDiff_two s hs V hV m
    have hv : Continuous (v m) := hC.continuous
    have hv' : Continuous (deriv (v m)) := hC.continuous_deriv (by norm_num)
    have h₁ := hχ'.continuous
    have h₂ := hχ'.continuous_deriv (by simp)
    dsimp only [J]
    fun_prop
  have hEeq (m : ℤ) : E m = ∫ r in a₀..b₀, ‖J m r‖^2 := by
    change (∫ r in Ioi a₀, ‖Real.sqrt (s * Real.cosh r) • actualRadialCoefficient F m r‖^2) = _
    calc
      _ = ∫ r in Ioi a₀, ‖J m r‖^2 := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        exact congrArg (fun z : ℂ => ‖z‖^2)
          (actual_graph_radial_cutoff_commutator_mode Γ u hu γ hγ χ hC₂ hinj hw d dχ
            hDiff hDiffχ m r (ha₀.trans hr))
      _ = _ := by
        rw [intervalIntegral.integral_of_le hA₀, ← integral_indicator measurableSet_Ioc,
          ← integral_indicator measurableSet_Ioi]
        congr 1
        funext r
        by_cases h₀ : a₀ < r
        · by_cases hb₀ : r ≤ b₀
          · simp [h₀,hb₀]
          · have hz := hJ0 m r (fun h => hb₀ (h.2.trans hb))
            simp [h₀,hb₀,hz]
        · simp [h₀]
  have hPt (m : ℤ) (r : ℝ) :
      ‖J m r‖^2 ≤ 2*M₂^2*‖v m r‖^2 + 8*M₁^2*(ζ r^2*‖deriv (v m) r‖^2) := by
    by_cases hz : r ∈ Icc a b
    · have hA := mul_le_mul_of_nonneg_right (hM₂ r) (norm_nonneg (v m r))
      have hB := mul_le_mul_of_nonneg_right (hM₁ r) (norm_nonneg (deriv (v m) r))
      have hN := norm_sub_le (-deriv (deriv χ) r • v m r) ((2*deriv χ r) • deriv (v m) r)
      have hn₁ : ‖(-deriv (deriv χ) r) • v m r‖ =
          |deriv (deriv χ) r| * ‖v m r‖ := by rw [norm_smul, Real.norm_eq_abs,abs_neg]
      have hn₂ : ‖(2*deriv χ r) • deriv (v m) r‖ =
          2*(|deriv χ r| * ‖deriv (v m) r‖) := by rw [norm_smul, Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num),mul_assoc]
      rw [hn₁,hn₂] at hN
      have hT : ‖J m r‖ ≤ M₂*‖v m r‖ + 2*(M₁*‖deriv (v m) r‖) :=
        hN.trans (add_le_add hA (mul_le_mul_of_nonneg_left hB (by norm_num)))
      have hSq := pow_le_pow_left₀ (norm_nonneg _) hT 2
      simp only [hζone r hz,one_pow,one_mul]
      nlinarith only [hSq,sq_nonneg (M₂*‖v m r‖-2*(M₁*‖deriv (v m) r‖))]
    · rw [hJ0 m r hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
  have hBound (m : ℤ) : E m ≤ 2*M₂^2*U m + 8*M₁^2*D m := by
    have hVₘ := conjugated_mode_contDiff_two s hs V hV m
    have hVnorm := hVₘ.continuous.norm.pow 2
    have hDnorm := (hζ.continuous.pow 2).mul ((hVₘ.continuous_deriv (by norm_num)).norm.pow 2)
    have hm₁ : IntervalIntegrable (fun r => 2*M₂^2*‖v m r‖^2) volume a₀ b₀ :=
      (hVnorm.const_mul _).intervalIntegrable _ _
    have hm₂ : IntervalIntegrable (fun r => 8*M₁^2*(ζ r^2*‖deriv (v m) r‖^2)) volume a₀ b₀ :=
      (hDnorm.const_mul _).intervalIntegrable _ _
    rw [hEeq]
    have hii := intervalIntegral.integral_mono_on hA₀ ((hJCont m).norm.pow 2 |>.intervalIntegrable a₀ b₀)
      (hm₁.add hm₂) (fun r _ => hPt m r)
    rw [intervalIntegral.integral_add hm₁ hm₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hii
    apply hii.trans
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp only [U]
    rw [intervalIntegral.integral_of_le hA₀]
    exact integral_mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
      (Eventually.of_forall fun _ => sq_nonneg _) (hUInt m)
  have hU2 : (∑' m, U m) ≤ U₂ := by
    have hsum : HasSum U (∫ z in Belt, ‖u z‖^2 ∂μ) := hU
    rw [hsum.tsum_eq]
    exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2)
      (Eventually.of_forall fun _ => sq_nonneg _)
  have hES : HasSum E (∫ z in Belt, ‖f z‖^2 ∂μ) := hP
  have hD' : Summable D ∧ (∑' m, D m) ≤ (1+4*K^2)*U₂+D₂ := hD
  have hUs : Summable U := hU.summable
  have hIne : (∫ z, ‖f z‖^2 ∂μ) ≤ 2*M₂^2*U₂ + 8*M₁^2*((1+4*K^2)*U₂+D₂) := by
    rw [hFeq, ← hES.tsum_eq]
    have ht := hES.summable.tsum_le_tsum hBound ((hUs.mul_left _).add (hD'.1.mul_left _))
    rw [Summable.tsum_add (hUs.mul_left _) (hD'.1.mul_left _), tsum_mul_left, tsum_mul_left] at ht
    exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left hU2 (by positivity))
      (mul_le_mul_of_nonneg_left hD'.2 (by positivity)))
  have hEq : hdχ.toLp dχ = hf.toLp f + hδ.toLp δ := by
    change _ = (hdχ.sub hδ).toLp (dχ-δ) + _
    rw [MemLp.toLp_sub hdχ hδ, sub_add_cancel]
  have hNorm := (norm_add_le (hf.toLp f) (hδ.toLp δ))
  rw [← hEq] at hNorm
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hSquare : ‖hdχ.toLp dχ‖^2 ≤ 2*(‖hf.toLp f‖^2+‖hδ.toLp δ‖^2) :=
    hSq.trans (by nlinarith only [sq_nonneg (‖hf.toLp f‖-‖hδ.toLp δ‖)])
  have hδSq := pow_le_pow_left₀ (norm_nonneg _) hδNorm 2
  rw [norm_toLp_sq_eq_integral μ f hf, norm_toLp_sq_eq_integral μ δ hδ] at hSquare
  have hδI := hδSq
  rw [norm_toLp_sq_eq_integral, norm_toLp_sq_eq_integral] at hδI
  have hBoundOut := hSquare.trans (mul_le_mul_of_nonneg_left (add_le_add hIne hδI) (by norm_num))
  rw [norm_toLp_sq_eq_integral μ u hu.2, norm_toLp_sq_eq_integral μ d hd]
  change _ ≤ (4*M₂^2 + 16*M₁^2*(1+4*K^2))*U₂ + (2+16*M₁^2)*D₂
  convert hBoundOut using 1 <;> ring

end WP.V5.Spectral.FunnelModes
