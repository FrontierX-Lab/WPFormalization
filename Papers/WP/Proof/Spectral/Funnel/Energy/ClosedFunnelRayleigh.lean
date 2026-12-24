import Papers.WP.Proof.Spectral.Funnel.Energy.ClosedFunnelCut

/-! Formula (K.16) for the actual closed-operator Rayleigh quotient. A
transition in the outer half of the allowed strip gives the exact exponent
by combining the norm bound with localization of the residual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.MovingArea WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups _root_.Topology InnerProductSpace

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- One physical cutoff within the original interval `[R,R+l]` satisfies
both the operator bound (K.15) and the Rayleigh bound (K.16). All constants
are independent of the model and the two cusps are retained. -/
theorem actual_closed_funnel_cut_K16_of_eigenGraph
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hU : 0 < ‖hu.1.2.toLp u‖)
    (hGraphU : let U := hu.1.2.toLp u
      (U, (1/4-k^2 : ℝ) • U) ∈ ActualOperator.closedDifferentialGraph Γ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (R l : ℝ) (hl : 0 < l) (hR : l ≤ R) :
    let C := 4 * Real.sqrt 40 * uniformFunnelCutoffConstant
    let β : ℝ := 1/4-k^2
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
      (∀ r, |deriv χ r| ≤ C / l) ∧ (∀ r, |deriv (deriv χ) r| ≤ C / l ^ 2) ∧
      let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
      ∃ hw : MemLp w 2 (OrbitSurface.area Γ), ∃ d : ActualOperator.H Γ,
        let W := hw.toLp w
        (W,d) ∈ ActualOperator.closedDifferentialGraph Γ ∧
        ‖d - β • W‖ ≤ C * l⁻¹ ^ 2 * Real.exp (-k*R) * ‖hu.1.2.toLp u‖ ∧
        0 < ‖W‖ ^ 2 ∧
        (inner ℂ W d).re / ‖W‖ ^ 2 - β ≤
          C * l⁻¹ ^ 2 * Real.exp (-2*k*R) / (1 - Real.exp (-2*k*R)) := by
  dsimp only
  let C := uniformFunnelCutoffConstant
  let C' := 4 * Real.sqrt 40 * C
  have hC : 0 < C := uniformFunnelCutoffConstant_pos
  have hsqrt : 1 ≤ Real.sqrt 40 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hC' : 0 < C' := mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hsqrt)) hC
  let β : ℝ := 1/4-k^2
  let μ := OrbitSurface.area Γ
  let U := hu.1.2.toLp u
  let l' := l/2
  let R' := R+l'
  have hl' : 0 < l' := half_pos hl
  have hRR : R ≤ R' := le_add_of_nonneg_right hl'.le
  have hR0 : 0 < R := hl.trans_le hR
  have hR' : l' ≤ R' := le_add_of_nonneg_left hR0.le
  have hFit : R'+l' = R+l := by dsimp only [R',l']; ring
  obtain ⟨χ,hχ,hBound,hNear,hFar,hD₁,hD₂,_,_,hw,d,hGraph,hRes,hOrth⟩ :=
    actual_closed_funnel_cut_residual_supported_of_eigenGraph Γ hG u k hk hu hGraphU γ hγ hinj R' l' hl' hR'
  let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
  let W := hw.toLp w
  let D := d-β • W
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  let Tail (r : ℝ) := OrbitSurface.projection Γ '' (e '' (Ici r ×ˢ Ico (0 : ℝ) 1))
  have hTmeas : MeasurableSet (Tail R) := by
    have he : MeasurableSet (e '' (Ici R ×ˢ Ico (0 : ℝ) 1)) :=
      e.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ici.prod measurableSet_Ico)
    exact he.image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn
      (hinj.mono (image_mono (prod_mono (fun r hr => hR0.trans_le hr) (Subset.refl _))))
  have hTsub : Tail R' ⊆ Tail R := image_mono (image_mono (prod_mono (Ici_subset_Ici.mpr hRR) (Subset.refl _)))
  let v := (Tail R).indicator w
  let hv := hw.indicator hTmeas
  let V := hv.toLp v
  have hPair : inner ℂ W D = inner ℂ V D := by
    have hg : ∀ᵐ x ∂μ, x ∈ Tail R' → (W-V) x = 0 := by
      filter_upwards [Lp.coeFn_sub W V, hw.coeFn_toLp, hv.coeFn_toLp] with x h h₁ h₂ hx
      change (W-V) x = W x - V x at h
      rw [h, h₁, h₂, indicator_of_mem (hTsub hx), sub_self]
    have h := hOrth (W-V) hg
    rw [inner_sub_left] at h
    exact sub_eq_zero.mp h
  let E := Real.exp (-k*R)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hE₂ : E^2 = Real.exp (-2*k*R) := by
    dsimp only [E]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hVol : (∫ x in Tail R, ‖u x‖ ^ 2 ∂μ) ≤ E^2 * ‖U‖^2 := by
    rw [hE₂, norm_toLp_sq_eq_integral]
    have h := actual_funnel_halfLine_mass_decay_of_injective_cell Γ u k hk hu γ hγ 0 R hR0.le hinj
    dsimp only at h
    rw [zero_add] at h
    rwa [setIntegral_congr_set (actual_fermi_closed_tail_ae_eq Γ γ hγ R)]
  have hTailNorm : ‖V‖ ^ 2 ≤ E^2 * ‖U‖^2 := by
    have hfun : (fun x => ‖v x‖^2) = (Tail R).indicator (fun x => ‖w x‖^2) := by
      funext x
      by_cases h : x ∈ Tail R <;> simp [v, h]
    rw [norm_toLp_sq_eq_integral, hfun, integral_indicator hTmeas]
    apply le_trans _ hVol
    have hWint := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
    have hUint := (memLp_two_iff_integrable_sq_norm hu.1.2.aestronglyMeasurable).mp hu.1.2
    apply integral_mono_ae hWint.integrableOn hUint.integrableOn
    filter_upwards [ae_restrict_mem hTmeas] with x hx
    obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hx
    have hP : (axialFermiChart (γ : SL(2, ℝ)) hγ (e p)).1 = p.1 :=
      congrArg Prod.fst ((axialFermiChart (γ : SL(2, ℝ)) hγ).apply_symm_apply p)
    have hr : 0 < (axialFermiChart (γ : SL(2, ℝ)) hγ (e p)).1 := by
      rw [hP]
      exact hR0.trans_le hp.1
    have h := actualFunnelRadialCutoff_pullback Γ γ hγ χ hinj _ hr
    rw [hP] at h
    change ‖w (OrbitSurface.projection Γ (e p))‖^2 ≤ ‖u (OrbitSurface.projection Γ (e p))‖^2
    dsimp only [w]
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hBound p.1).1]
    exact pow_le_pow_left₀ (mul_nonneg (hBound p.1).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hBound p.1).2) 2
  have hVnorm : ‖V‖ ≤ E*‖U‖ := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (mul_nonneg hE (norm_nonneg _)) (by decide : 2 ≠ 0)
    rw [mul_pow] at hh
    exact (not_lt_of_ge hTailNorm) hh
  have hHalf : l'⁻¹ = 2 * l⁻¹ := by dsimp only [l']; rw [inv_div, div_eq_mul_inv]
  have hRes' : ‖D‖ ≤ C' * l⁻¹ ^ 2 * E * ‖U‖ := by
    have hB : ‖D‖^2 ≤ (C' * l⁻¹ ^ 2 * E * ‖U‖)^2 := by
      refine hRes.trans_eq ?_
      dsimp only [R',C']
      rw [add_sub_cancel_right, ← hE₂, hHalf]
      simp only [mul_pow, ← pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 40)]
      ring
    by_contra! h
    have hNN : 0 ≤ C' * l⁻¹ ^ 2 * E * ‖U‖ := by positivity
    exact (not_lt_of_ge hB) (pow_lt_pow_left₀ h hNN (by decide : 2 ≠ 0))
  have hEn : (inner ℂ W D).re ≤ (C' * l⁻¹ ^ 2 * E^2) * ‖U‖ ^ 2 := by
    rw [hPair]
    calc
      _ ≤ ‖inner ℂ V D‖ := Complex.re_le_norm _
      _ ≤ ‖V‖ * ‖D‖ := norm_inner_le_norm _ _
      _ ≤ (E * ‖U‖) * (C' * l⁻¹ ^ 2 * E * ‖U‖) :=
        mul_le_mul hVnorm hRes' (norm_nonneg _) (mul_nonneg hE (norm_nonneg _))
      _ = _ := by ring
  have hNearR (r : ℝ) (hr : r ≤ R) := hNear r (hr.trans hRR)
  have hWmass : (1-E^2)*‖U‖^2 ≤ ‖W‖^2 := by
    rw [hE₂, norm_toLp_sq_eq_integral, norm_toLp_sq_eq_integral]
    exact (actual_funnel_cutoff_square_mass Γ u k hk hu γ hγ R hR0.le χ hχ.continuous
      (fun r => by rw [abs_of_nonneg (hBound r).1]; exact (hBound r).2) hNearR hinj).2
  have hDen : 0 < 1-E^2 := by
    rw [hE₂]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hWD : 0 < (1-E^2)*‖U‖^2 := mul_pos hDen (sq_pos_of_pos hU)
  have hWM : 0 < ‖W‖^2 := hWD.trans_le hWmass
  have hEnergy : (inner ℂ W D).re = (inner ℂ W d).re - β * ‖W‖^2 := by
    dsimp only [D]
    rw [inner_sub_right, Complex.sub_re, ← IsScalarTower.algebraMap_smul ℂ β W, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    change (inner ℂ W d).re - ((β : ℂ) * ((‖W‖ : ℝ) : ℂ)^2).re =
      (inner ℂ W d).re - β * ‖W‖^2
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨χ,hχ,hBound,hNearR, ?_, ?_, ?_,hw,d,hGraph,hRes',hWM, ?_⟩
  · simpa only [hFit] using hFar
  · intro r
    have h := hD₁ r
    change |deriv χ r| ≤ C / l' at h
    apply h.trans
    dsimp only [C',l']
    apply (div_le_div_iff₀ hl' hl).mpr
    dsimp only [l']
    nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) hC.le, mul_pos hC hl]
  · intro r
    have h := hD₂ r
    change |deriv (deriv χ) r| ≤ C / l'^2 at h
    apply h.trans
    rw [div_eq_mul_inv, ← inv_pow, hHalf, div_eq_mul_inv, ← inv_pow]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hsqrt) hC.le) (sq_nonneg l⁻¹)]
  · have hNum : 0 ≤ C' * l⁻¹ ^ 2 * E^2 := by positivity
    calc
      _ = (inner ℂ W D).re / ‖W‖^2 := by
        rw [hEnergy, sub_div, mul_div_cancel_right₀ β hWM.ne']
      _ ≤ (C' * l⁻¹^2 * E^2) * ‖U‖^2 / ‖W‖^2 :=
        div_le_div_of_nonneg_right hEn hWM.le
      _ ≤ (C' * l⁻¹^2 * E^2) * ‖U‖^2 / ((1-E^2)*‖U‖^2) :=
        div_le_div_of_nonneg_left (mul_nonneg hNum (sq_nonneg _)) hWD hWmass
      _ = _ := by
        rw [mul_div_mul_right _ _ (sq_pos_of_pos hU).ne', hE₂]

theorem actual_closed_funnel_cut_K16
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u)
    (hU : 0 < ‖hu.1.2.toLp u‖)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (R l : ℝ) (hl : 0 < l) (hR : l ≤ R) :
    let C := 4 * Real.sqrt 40 * uniformFunnelCutoffConstant
    let β : ℝ := 1/4-k^2
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r ≤ R, χ r = 1) ∧ (∀ r ≥ R+l, χ r = 0) ∧
      (∀ r, |deriv χ r| ≤ C / l) ∧ (∀ r, |deriv (deriv χ) r| ≤ C / l ^ 2) ∧
      let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
      ∃ hw : MemLp w 2 (OrbitSurface.area Γ), ∃ d : ActualOperator.H Γ,
        let W := hw.toLp w
        (W,d) ∈ ActualOperator.closedDifferentialGraph Γ ∧
        ‖d - β • W‖ ≤ C * l⁻¹ ^ 2 * Real.exp (-k*R) * ‖hu.1.2.toLp u‖ ∧
        0 < ‖W‖ ^ 2 ∧
        (inner ℂ W d).re / ‖W‖ ^ 2 - β ≤
          C * l⁻¹ ^ 2 * Real.exp (-2*k*R) / (1 - Real.exp (-2*k*R)) :=
  actual_closed_funnel_cut_K16_of_eigenGraph Γ hG u k hk hu hU
    (actual_eigenSection_graph Γ hG u _ hu) γ hγ hinj R l hl hR

end WP.V5.Spectral.FunnelModes
