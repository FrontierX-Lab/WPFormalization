import Papers.WP.Proof.Geometry.ActualCuspDisk.BoundaryArcTransport
import Papers.WP.Proof.Geometry.ActualCompactCalibration.CutoffScalars

/-! A fixed collar inside the stock cap chart controls the chord of two
cap points along any actual path, even one leaving the cap or its chart. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology Interval ContDiff

namespace WP.V5.Spectral.CuspDisk
open WP.V5.Local WP.V5.Local.WPSource WP.V5.Local.Representation
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

/-- A fixed stock chart controls chords of actual cap points along every
global C¹ curve, even one that leaves that chart. The same bound applies to
any covering atlas with the fixed stock tensor along its center charts. -/
theorem stock_cap_chord_le_any_original_path_segment :
    ∃ K : ℝ, 0 < K ∧ ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ],
      ∀ (A : CountableAtlas (FilledPoint Γ)) (W : AtlasWeight (FilledPoint Γ) A),
        (∀ (γ : ℝ → FilledPoint Γ), IsC1Curve A γ →
          ∀ (c : ParabolicCuspClass Γ) (t : ℝ),
          let p := newPoint Γ c
          γ t ∈ (chartAt ℂ p).source →
          ContDiffAt ℝ 1 ((chartAt ℂ p) ∘ γ) t ∧
          curveSpeed W γ t = Real.sqrt (centerWeight (chartAt ℂ p (γ t))) *
            ‖fderiv ℝ ((chartAt ℂ p) ∘ γ) t 1‖) →
      ∀ (c : ParabolicCuspClass Γ) (γ : ℝ → FilledPoint Γ), IsC1Curve A γ →
        ∀ a b : ℝ, a ≤ b →
        let p := newPoint Γ c
        γ a ∈ (chartAt ℂ p).source → γ b ∈ (chartAt ℂ p).source →
        ‖chartAt ℂ p (γ a)‖ ≤ capRadius → ‖chartAt ℂ p (γ b)‖ ≤ capRadius →
        ENNReal.ofReal ‖chartAt ℂ p (γ b) - chartAt ℂ p (γ a)‖ ≤
          ENNReal.ofReal K * curveSegmentLength W γ a b := by
  have hR : capRadius < fillRadius := cuspDiskRadius_strictMono
    WP.V5.Spectral.CuspAngularNorm.normInnerCut_pos WP.V5.Spectral.PlanarCutoffs.normInnerCut_lt_fillCut
  let R := (capRadius + fillRadius) / 2
  have hR₀ : capRadius < R := by dsimp [R]; linarith
  have hR₁ : R < fillRadius := by dsimp [R]; linarith
  let χ : ContDiffBump (0 : ℂ) := ⟨capRadius, R, capRadius_positive, hR₀⟩
  let φ (z : ℂ) := χ z • z
  have hφ : ContDiff ℝ 1 φ := (χ.contDiff : ContDiff ℝ 1 χ).smul contDiff_id
  have hContinuous : Continuous (fun z : ℂ => ‖fderiv ℝ φ z‖) :=
    (hφ.continuous_fderiv (by norm_num)).norm
  have hNotEmpty : (closedBall (0 : ℂ) fillRadius).Nonempty :=
    ⟨0, mem_closedBall_self (le_of_lt (capRadius_positive.trans hR))⟩
  obtain ⟨z₀, _, hMax⟩ := (isCompact_closedBall (0 : ℂ) fillRadius).exists_isMaxOn
    hNotEmpty hContinuous.continuousOn
  let K := max 1 ‖fderiv ℝ φ z₀‖
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hBound (z : ℂ) (hz : ‖z‖ ≤ fillRadius) : ‖fderiv ℝ φ z‖ ≤ K :=
    (hMax (by simpa only [mem_closedBall,dist_zero_right] using hz)).trans (le_max_right _ _)
  obtain ⟨m, _, hm, _, hWeight⟩ := fixed_centerWeight_bounds
  let C₀ := K / Real.sqrt m
  have hC₀ : 0 < C₀ := div_pos hK (Real.sqrt_pos.mpr hm)
  refine ⟨C₀, hC₀, ?_⟩
  intro Γ _ _ A W hRead c γ hγ a b hab p haSource hbSource ha hb
  classical
  let e := chartAt ℂ p
  let H : ℝ → ℂ := e ∘ γ
  let F (t : ℝ) : ℂ := if γ t ∈ e.source then φ (H t) else 0
  let Q : Set (FilledPoint Γ) := e.symm '' closedBall 0 R
  have hTarget : closedBall (0 : ℂ) R ⊆ e.target := by
    intro z hz
    change z ∈ (centerFilledChart Γ c).target
    rw [centerFilledChart_target]
    exact (by simpa only [mem_closedBall,dist_zero_right] using hz : ‖z‖ ≤ R).trans_lt hR₁
  have hQ : IsClosed Q := ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn
    (e.continuousOn_symm.mono hTarget)).isClosed
  have hQSub : Q ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hTarget hz)
  have hAt (t : ℝ) : ContDiffAt ℝ 1 F t ∧
      ‖deriv F t‖ ≤ C₀ * curveSpeed W γ t := by
    by_cases ht : γ t ∈ e.source
    · have hNear : ∀ᶠ s in 𝓝 t, γ s ∈ e.source :=
        hγ.1.continuousAt.eventually (e.open_source.mem_nhds ht)
      have hEq : F =ᶠ[𝓝 t] φ ∘ H := hNear.mono (fun s hs => ite_eq_left hs)
      have hReadAt := hRead γ hγ c t ht
      have hHD : ContDiffAt ℝ 1 H t := hReadAt.1
      have hComp : HasFDerivAt (φ ∘ H)
          (fderiv ℝ φ (H t) ∘L fderiv ℝ H t) t :=
        ((hφ.differentiable (by norm_num) (H t)).hasFDerivAt).comp t
          (hHD.differentiableAt (by norm_num)).hasFDerivAt
      refine ⟨(hφ.contDiffAt.comp t hHD).congr_of_eventuallyEq hEq, ?_⟩
      have hNorm : ‖H t‖ ≤ fillRadius := by
        have hMem := e.map_source ht
        change H t ∈ (centerFilledChart Γ c).target at hMem
        rw [centerFilledChart_target] at hMem
        exact (show ‖H t‖ < fillRadius from hMem).le
      have hCoef : m ≤ centerWeight (H t) := (hWeight _ hNorm).1
      rw [← fderiv_apply_one_eq_deriv, hEq.fderiv_eq, hComp.fderiv]
      change ‖fderiv ℝ φ (H t) (fderiv ℝ H t 1)‖ ≤ _
      calc
        _ ≤ ‖fderiv ℝ φ (H t)‖ * ‖fderiv ℝ H t 1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * ‖fderiv ℝ H t 1‖ :=
          mul_le_mul_of_nonneg_right (hBound _ hNorm) (norm_nonneg _)
        _ = C₀ * (Real.sqrt m * ‖fderiv ℝ H t 1‖) := by
          dsimp [C₀]
          field_simp [(Real.sqrt_pos.mpr hm).ne']
        _ ≤ _ := by
          rw [hReadAt.2]
          gcongr
          exact hCoef
    · have hNear : ∀ᶠ s in 𝓝 t, γ s ∉ Q :=
        hγ.1.continuousAt.eventually (hQ.isOpen_compl.mem_nhds (fun hx => ht (hQSub hx)))
      have hEq : F =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) := by
        filter_upwards [hNear] with s hs
        by_cases hSrc : γ s ∈ e.source
        · have hNot : H s ∉ closedBall (0 : ℂ) R :=
            fun hz => hs ⟨H s,hz,e.left_inv hSrc⟩
          have hZero := χ.zero_of_le_dist
            ((not_le.mp (fun h => hNot (mem_closedBall.mpr h))).le : R ≤ dist (H s) 0)
          change (if γ s ∈ e.source then φ (H s) else 0) = 0
          rw [ite_eq_left hSrc]
          simp [φ,hZero]
        · exact ite_eq_right hSrc
      refine ⟨contDiffAt_const.congr_of_eventuallyEq hEq, ?_⟩
      rw [hEq.deriv_eq, deriv_const, norm_zero]
      unfold curveSpeed coordinateSpeed
      positivity
  have hCont : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr (fun t => (hAt t).1)
  have hInt : IntervalIntegrable (deriv F) volume a b := hCont.continuous_deriv_one.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_deriv_eq_sub
    (f := F) (a := a) (b := b) (fun t _ => hCont.differentiable (by norm_num) t) hInt
  have hChord := intervalIntegral.norm_integral_le_integral_norm (f := deriv F) (μ := volume) hab
  rw [hFTC] at hChord
  have hOn (t : ℝ) (ht : γ t ∈ e.source) (hNorm : ‖H t‖ ≤ capRadius) : F t = H t := by
    have hOne := χ.one_of_mem_closedBall (x := H t) (mem_closedBall.mpr (by simpa using hNorm))
    change (if γ t ∈ e.source then φ (H t) else 0) = H t
    rw [ite_eq_left ht]
    simp [φ,hOne]
  rw [hOn a haSource ha, hOn b hbSource hb] at hChord
  have hInt' : IntegrableOn (fun t => ‖deriv F t‖) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (hCont.continuous_deriv_one.norm.intervalIntegrable _ _)
  calc
    _ ≤ ENNReal.ofReal (∫ t in a..b, ‖deriv F t‖) := ENNReal.ofReal_le_ofReal hChord
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv F t‖ := by
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      exact ofReal_integral_eq_lintegral_ofReal hInt' (ae_of_all _ fun _ => norm_nonneg _)
    _ ≤ ∫⁻ t in Icc a b, ENNReal.ofReal C₀ * ENNReal.ofReal (curveSpeed W γ t) := by
      apply lintegral_mono
      intro t
      change ENNReal.ofReal ‖deriv F t‖ ≤
        ENNReal.ofReal C₀ * ENNReal.ofReal (curveSpeed W γ t)
      rw [← ENNReal.ofReal_mul hC₀.le]
      exact ENNReal.ofReal_le_ofReal (hAt t).2
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The actual cap-coordinate chord is bounded by the length of any
global C¹ curve segment joining its two endpoints. The segment need
not stay in the disk or the stock chart. -/
theorem actual_stock_cap_chord_le_any_path_segment :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      ∀ c (γ : ℝ → FilledPoint C.lift.group), IsC1Curve (actualAtlas C) γ →
        ∀ a b : ℝ, a ≤ b →
        let p := newPoint C.lift.group c
        γ a ∈ (chartAt ℂ p).source → γ b ∈ (chartAt ℂ p).source →
        ‖chartAt ℂ p (γ a)‖ ≤ capRadius → ‖chartAt ℂ p (γ b)‖ ≤ capRadius →
        ENNReal.ofReal ‖chartAt ℂ p (γ b) - chartAt ℂ p (γ a)‖ ≤
          ENNReal.ofReal C₀ * curveSegmentLength (actualWeight C) γ a b := by
  obtain ⟨K,hK,h⟩ := stock_cap_chord_le_any_original_path_segment
  refine ⟨K,hK,?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  apply h C.lift.group (actualAtlas C) (actualWeight C)
  intro γ hγ c t p ht
  exact original_curve_speed_readout C γ hγ p t ht

private theorem diskIntrinsicEDist_le_chord {b M : ℝ}
    (hUpper : ∀ z : ℂ, ‖z‖ ≤ 1 → diskFactor b z ≤ M)
    (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    diskIntrinsicEDist b x y ≤ ENNReal.ofReal (Real.sqrt M * ‖y - x‖) := by
  let γ (t : ℝ) := x + t • (y - x)
  have hγ : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have h0 : γ 0 = x := by simp [γ]
  have h1 : γ 1 = y := by simp [γ]
  have hDisk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖γ t‖ ≤ 1 := by
    have hEq : γ t = (1 - t) • x + t • y := by
      dsimp [γ]
      push_cast
      ring
    rw [hEq]
    calc
      _ ≤ ‖(1 - t) • x‖ + ‖t • y‖ := norm_add_le _ _
      _ = (1 - t) * ‖x‖ + t * ‖y‖ := by
        simp only [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * 1 + t * 1 := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hy ht.1)
      _ = 1 := by ring
  have hDeriv (t : ℝ) : deriv γ t = y - x := by
    have hD := ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa only [id_eq, one_smul] using hD.deriv
  have hPath : diskIntrinsicEDist b x y ≤ diskCurveLength b γ :=
    iInf_le_of_le γ (iInf_le_of_le hγ (iInf_le_of_le h0
      (iInf_le_of_le h1 (iInf_le _ hDisk))))
  apply hPath.trans
  calc
    _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt M * ‖y - x‖) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro t ht
      rw [hDeriv]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (hUpper _ (hDisk t (Ioc_subset_Icc_self ht)))) (norm_nonneg _))
    _ = _ := by simp [lintegral_const,Real.volume_Ioc]

/-- Two endpoints on the same real cap boundary can always be joined
along its horocycle at uniform cost in the original length. The
segment between them may traverse any other region. -/
theorem actual_fixed_cap_ambient_segment_replacement :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n),
      letI := C.discrete
      letI := C.free
      ∀ c (γ : ℝ → FilledPoint C.lift.group), IsC1Curve (actualAtlas C) γ →
        ∀ a b : ℝ, a ≤ b →
        let p := newPoint C.lift.group c
        γ a ∈ (chartAt ℂ p).source → γ b ∈ (chartAt ℂ p).source →
        ‖chartAt ℂ p (γ a)‖ = capRadius → ‖chartAt ℂ p (γ b)‖ = capRadius →
        ∃ β : ℝ → FilledPoint C.lift.group, IsC1Curve (actualAtlas C) β ∧
          β 0 = γ a ∧ β 1 = γ b ∧ (∀ t, ‖chartAt ℂ p (β t)‖ = capRadius) ∧
          curveLength (actualWeight C) β ≤ ENNReal.ofReal C₀ *
            curveSegmentLength (actualWeight C) γ a b := by
  obtain ⟨D, hD, hArc⟩ := actual_fixed_cap_boundary_arc_length_le_intrinsic
  obtain ⟨K, hK, hChord⟩ := actual_stock_cap_chord_le_any_path_segment
  obtain ⟨_, M, _, hM, hBounds⟩ := fixed_disk_uniform_bounds capCircumference_pos
  let C₀ := (D * Real.sqrt M / capRadius) * K
  have hScale : 0 < D * Real.sqrt M / capRadius :=
    div_pos (mul_pos hD (Real.sqrt_pos.mpr hM)) capRadius_positive
  refine ⟨C₀, mul_pos hScale hK, ?_⟩
  intro Γ n C
  let := C.discrete
  let := C.free
  intro c γ hγ a b hab p haSource hbSource ha hb
  let x := chartAt ℂ p (γ a)
  let y := chartAt ℂ p (γ b)
  let x₀ := x / (capRadius : ℂ)
  let y₀ := y / (capRadius : ℂ)
  have hR0 : (capRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr capRadius_positive.ne'
  have hx₀ : ‖x₀‖ = 1 := by
    unfold x₀
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg capRadius_positive.le,
      show ‖x‖ = capRadius from ha, div_self capRadius_positive.ne']
  have hy₀ : ‖y₀‖ = 1 := by
    unfold y₀
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg capRadius_positive.le,
      show ‖y‖ = capRadius from hb, div_self capRadius_positive.ne']
  obtain ⟨β,hβ,h0,h1,hB,hLength⟩ := hArc Γ n C c x₀ y₀ hx₀ hy₀
  have h0' : β 0 = γ a := by
    rw [h0, show (capRadius : ℂ) * x₀ = x by unfold x₀; field_simp]
    exact (chartAt ℂ p).left_inv haSource
  have h1' : β 1 = γ b := by
    rw [h1, show (capRadius : ℂ) * y₀ = y by unfold y₀; field_simp]
    exact (chartAt ℂ p).left_inv hbSource
  have hUpper := diskIntrinsicEDist_le_chord (fun z hz => (hBounds z hz).2) x₀ y₀ hx₀.le hy₀.le
  have hAmbient : ENNReal.ofReal ‖y - x‖ ≤
      ENNReal.ofReal K * curveSegmentLength (actualWeight C) γ a b :=
    hChord Γ n C c γ hγ a b hab haSource hbSource ha.le hb.le
  have hDiff : ‖y₀ - x₀‖ = ‖y - x‖ / capRadius := by
    unfold y₀ x₀
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg capRadius_positive.le]
  refine ⟨β,hβ,h0',h1',hB,hLength.trans ?_⟩
  calc
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal (Real.sqrt M * ‖y₀ - x₀‖) := by gcongr
    _ = ENNReal.ofReal (D * Real.sqrt M / capRadius) * ENNReal.ofReal ‖y - x‖ := by
      rw [hDiff, ← ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_mul hScale.le]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (D * Real.sqrt M / capRadius) *
        (ENNReal.ofReal K * curveSegmentLength (actualWeight C) γ a b) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hScale.le]

end WP.V5.Spectral.CuspDisk
