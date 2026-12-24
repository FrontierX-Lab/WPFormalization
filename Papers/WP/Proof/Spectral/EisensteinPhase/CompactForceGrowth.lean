import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticCuspResolventFamily

/-! The explicit compact incoming-wave defect has linear L² growth on
the fixed strip between the critical line and the initial region. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

private theorem cutoff_coefficient_bound {T : ℝ} {f : ℝ → ℂ} (hf : Continuous f)
    (hOut : ∀ y ∉ Icc T (T+1), f y = 0) : ∃ R ≥ 0, ∀ y, ‖f y‖ ≤ R := by
  obtain ⟨R,hR⟩ := (isCompact_Icc.image hf.norm).bddAbove
  refine ⟨max R 0,le_max_right _ _,fun y => ?_⟩
  by_cases hy : y ∈ Icc T (T+1)
  · exact (hR (mem_image_of_mem (fun z => ‖f z‖) hy)).trans (le_max_left _ _)
  · rw [hOut y hy,norm_zero]
    exact le_max_right _ _

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

theorem original_compact_cusp_force_strip_growth
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) {T : ℝ} (hT : C.height j<T)
    (F : ℂ → ActualOperator.H Γ)
    (hF : ∀ s, (F s : ActualPDE.Surface Γ→ℂ) =ᵐ[ActualPDE.surfaceArea Γ]
      explicitActualCuspForce Γ C j s T) :
    ∃ B ≥ 0, ∀ s : ℂ, (1/2:ℝ)≤Complex.re s → Complex.re s≤2 → ‖F s‖≤B*(1+‖s‖) := by
  have : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨hArea.lt_top⟩
  let a := incomingCuspDefectConstant T
  let b := incomingCuspDefectLinear T
  have haOut (y : ℝ) (hy : y ∉ Icc T (T+1)) : a y = 0 :=
    (incomingCuspDefect_coefficients_zero_outside hy).1
  have hbOut (y : ℝ) (hy : y ∉ Icc T (T+1)) : b y = 0 :=
    (incomingCuspDefect_coefficients_zero_outside hy).2
  obtain ⟨A,hA,ha⟩ := cutoff_coefficient_bound (incomingCuspDefectConstant_continuous T) haOut
  obtain ⟨B,hB,hb⟩ := cutoff_coefficient_bound (incomingCuspDefectLinear_continuous T) hbOut
  let R : ℝ := (A+B)*(max 1 (T+1))^2
  have hR : 0≤R := by unfold R; positivity
  let M : ℝ := measureUnivNNReal (ActualPDE.surfaceArea Γ) ^ ((2:ENNReal).toReal)⁻¹
  refine ⟨M*R,mul_nonneg (by unfold M; positivity) hR,fun s hs hs' => ?_⟩
  let φ := incomingCuspRadialDefect s T
  have hZero (y : ℝ) (hy : y≤C.height j) : φ y=0 := by
    have hy' : y ∉ Icc T (T+1) := fun hh => (not_le_of_gt (hy.trans_lt hT)) hh.1
    simp [φ,incomingCuspRadialDefect,←show a = incomingCuspDefectConstant T from rfl,
      ←show b = incomingCuspDefectLinear T from rfl,haOut y hy',hbOut y hy']
  have hRad (y : ℝ) : ‖φ y‖≤R*(1+‖s‖) := by
    by_cases hy : y∈Icc T (T+1)
    · have hy0 : 0<y := ((C.height_pos j).trans hT).trans_le hy.1
      have hWave : ‖complexLogHeightWave s y‖≤(max 1 (T+1))^2 := by
        rw [complexLogHeightWave,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,mul_zero,sub_zero,mul_comm (Complex.re s) (Real.log y),
          ←Real.rpow_def_of_pos hy0]
        have hY : y ^ s.re ≤ (max 1 (T+1)) ^ s.re := Real.rpow_le_rpow hy0.le (hy.2.trans (le_max_right _ _)) (by linarith : (0:ℝ)≤Complex.re s)
        rw [←Real.rpow_two]
        exact hY.trans (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hs')
      change ‖(a y+s*b y)*complexLogHeightWave s y‖≤_
      rw [norm_mul]
      refine (mul_le_mul (norm_add_le _ _) hWave (norm_nonneg _) (by positivity)).trans ?_
      rw [norm_mul]
      have hLin : ‖a y‖+‖s‖*‖b y‖ ≤ (A+B)*(1+‖s‖) := by
        calc
          _ ≤ A+‖s‖*B := add_le_add (ha y) (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _))
          _ ≤ _ := by nlinarith only [hA,hB,mul_nonneg hA (norm_nonneg s)]
      unfold R
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hLin (sq_nonneg _)
    · change ‖(a y+s*b y)*complexLogHeightWave s y‖≤_
      rw [haOut y hy,hbOut y hy,mul_zero,add_zero,zero_mul,norm_zero]
      positivity
  have hPoint (x : ActualPDE.Surface Γ) : ‖explicitActualCuspForce Γ C j s T x‖≤R*(1+‖s‖) := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
    rw [explicitActualCuspForce,cuspProfile_projection,cuspProfileUpstairs]
    change ‖∑' q : CuspCosets Γ C j,φ (cuspCosetHeight Γ C j q z)‖≤_
    by_cases h : ∃ q : CuspCosets Γ C j, C.height j<cuspCosetHeight Γ C j q z
    · obtain ⟨q,hq⟩ := h
      rw [tsum_eq_single q]
      · exact hRad _
      · intro r hr
        exact hZero _ (le_of_not_gt fun hR => hr (deep_cuspCosetHeight_unique Γ C j hR hq))
    · have hAll (q : CuspCosets Γ C j) : φ (cuspCosetHeight Γ C j q z)=0 :=
        hZero _ (le_of_not_gt fun hq => h ⟨q,hq⟩)
      simp only [hAll,tsum_zero,norm_zero]
      positivity
  have hNorm := Lp.norm_le_of_ae_bound (f := F s)
    (show 0≤R*(1+‖s‖) by positivity) (by
      filter_upwards [hF s] with x hx
      rw [hx]
      exact hPoint x)
  simpa only [M,mul_assoc] using hNorm

#print axioms original_compact_cusp_force_strip_growth

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
