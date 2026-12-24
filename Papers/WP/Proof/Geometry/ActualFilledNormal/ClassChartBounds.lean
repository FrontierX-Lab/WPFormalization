import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassMetricRules
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.Segments
import Papers.WP.Proof.Geometry.ActualCompactCalibration.CutoffScalars

/-! The original path infimum has the original filled topology. Local
upper bounds use flat segments, and lower exit costs use an actual compactly
supported smooth chart bump on the same manifold. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ContDiff ENNReal Interval

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "A" => groupActualAtlas Γ
local notation "W" => groupActualWeight Γ

theorem group_chart_curve_c1 (p : FilledPoint Γ) (f : ℝ → ℂ)
    (hf : ContDiff ℝ 1 f) (hT : ∀ t, f t ∈ (chartAt ℂ p).target) :
    IsC1Curve A ((chartAt ℂ p).symm ∘ f) := by
  refine ⟨(chartAt ℂ p).continuousOn_symm.comp_continuous hf.continuous hT,?_⟩
  intro i
  let g := (chartAt ℂ p).symm.trans ((groupActualAtlas Γ).chart i)
  have hg : ContDiffOn ℂ 1 g g.source :=
    (filled_transition Γ (chartAt ℂ p) ((groupActualAtlas Γ).chart i)
      (chart_mem_atlas ℂ p) ((groupActualAtlas Γ).mem_atlas i)).of_le (by simp)
  change ContDiffOn ℝ 1 (g ∘ f) _
  exact (hg.restrict_scalars ℝ).comp hf.contDiffOn (fun t ht => ⟨hT t,ht⟩)

/-- Actual physical length of a flat coordinate chord with a controlled
weight, with the same global endpoint parametrization as the original metric. -/
theorem group_flat_chart_chord_length_le (p : FilledPoint Γ) (z₀ z₁ : ℂ) (M : ℝ)
    (hT : ∀ t : ℝ, flatSegment z₀ z₁ t ∈ (chartAt ℂ p).target)
    (hW : ∀ t : ℝ, groupPointCoefficient Γ p (flatSegment z₀ z₁ t) ≤ M) :
    curveLength W ((chartAt ℂ p).symm ∘ flatSegment z₀ z₁) ≤
      ENNReal.ofReal (Real.sqrt M * ‖z₁-z₀‖) := by
  let e := chartAt ℂ p
  let f := flatSegment z₀ z₁
  let γ := e.symm ∘ f
  have hγ : IsC1Curve A γ := group_chart_curve_c1 Γ p f (flatSegment_c1 _ _) hT
  have hRead (t : ℝ) : curveSpeed W γ t =
      Real.sqrt (groupPointCoefficient Γ p (f t)) * ‖fderiv ℝ f t 1‖ := by
    have hDom : γ t ∈ e.source := e.map_target (hT t)
    have hComp : e ∘ γ = f := funext (fun s => e.right_inv (hT s))
    have h := (group_curve_speed_readout Γ γ hγ p t hDom).2
    change curveSpeed W γ t = Real.sqrt (groupPointCoefficient Γ p ((e ∘ γ) t)) *
      ‖fderiv ℝ (e ∘ γ) t 1‖ at h
    rwa [hComp] at h
  have hL : curveLength W γ ≤ ENNReal.ofReal (Real.sqrt M) *
      ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ‖fderiv ℝ f t 1‖ := by
    unfold curveLength
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro t
    change ENNReal.ofReal (curveSpeed W γ t) ≤ ENNReal.ofReal (Real.sqrt M) *
      ENNReal.ofReal ‖fderiv ℝ f t 1‖
    rw [hRead t,← ENNReal.ofReal_mul (Real.sqrt_nonneg M)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hW t)) (norm_nonneg _))
  unfold f at hL
  rw [flatSegment_length,← ENNReal.ofReal_mul (Real.sqrt_nonneg M)] at hL
  exact hL

theorem group_intrinsicEDist_le_chart_chord (p : FilledPoint Γ)
    (z₀ z₁ : ℂ) (R M : ℝ)
    (hT : ∀ z ∈ closedBall z₀ R, z ∈ (chartAt ℂ p).target)
    (hW : ∀ z ∈ closedBall z₀ R, groupPointCoefficient Γ p z ≤ M)
    (hz : z₁ ∈ closedBall z₀ R) :
    intrinsicEDist W ((chartAt ℂ p).symm z₀) ((chartAt ℂ p).symm z₁) ≤
      ENNReal.ofReal (Real.sqrt M * ‖z₁-z₀‖) := by
  let e := chartAt ℂ p
  let f := flatSegment z₀ z₁
  let γ := e.symm ∘ f
  have hB (t : ℝ) : f t ∈ closedBall z₀ R := by
    rw [mem_closedBall,dist_eq_norm]
    exact (flatSegment_stays z₀ z₁ t).trans (by simpa only [mem_closedBall,dist_eq_norm] using hz)
  have hγ : IsC1Curve A γ := group_chart_curve_c1 Γ p f (flatSegment_c1 _ _) (fun t => hT _ (hB t))
  have h₀ : γ 0 = e.symm z₀ := congrArg e.symm (flatSegment_zero z₀ z₁)
  have h₁ : γ 1 = e.symm z₁ := congrArg e.symm (flatSegment_one z₀ z₁)
  apply (intrinsicEDist_le_curveLength W hγ h₀ h₁).trans
  exact group_flat_chart_chord_length_le Γ p z₀ z₁ M
    (fun t => hT _ (hB t)) (fun t => hW _ (hB t))

private theorem group_curve_exit_cost
    (p : FilledPoint Γ) (R m : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hT : ∀ z ∈ closedBall (chartAt ℂ p p) R, z ∈ (chartAt ℂ p).target)
    (hW : ∀ z ∈ closedBall (chartAt ℂ p p) R, m ≤ groupPointCoefficient Γ p z) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ → FilledPoint Γ, IsC1Curve A γ → γ 0 = p →
      γ 1 ∉ (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) R →
      ENNReal.ofReal (1/C) ≤ curveLength W γ := by
  classical
  let e := chartAt ℂ p
  let z₀ := e p
  let χ : ContDiffBump z₀ := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  have hCont : Continuous (fun z : ℂ => ‖fderiv ℝ χ z‖) :=
    (hχ.continuous_fderiv (by norm_num)).norm
  obtain ⟨z,_,hMax⟩ := (isCompact_closedBall z₀ R).exists_isMaxOn
    ⟨z₀,mem_closedBall_self hR.le⟩ hCont.continuousOn
  let K := max 1 ‖fderiv ℝ χ z‖
  let C := K / Real.sqrt m
  have hC : 0 < C := div_pos (zero_lt_one.trans_le (le_max_left _ _)) (Real.sqrt_pos.mpr hm)
  refine ⟨C,hC,?_⟩
  intro γ hγ h₀ h₁
  let H := e ∘ γ
  let Q := e.symm '' closedBall z₀ R
  let F (t : ℝ) : ℝ := if γ t ∈ e.source then χ (H t) else 0
  have hQ : IsClosed Q :=
    ((isCompact_closedBall z₀ R).image_of_continuousOn (e.continuousOn_symm.mono hT)).isClosed
  have hAt (t : ℝ) : ContDiffAt ℝ 1 F t ∧ ‖deriv F t‖ ≤ C * curveSpeed W γ t := by
    by_cases ht : γ t ∈ Q
    · obtain ⟨v,hv,hvγ⟩ := ht
      have hSrc : γ t ∈ e.source := hvγ ▸ e.map_target (hT _ hv)
      have hHt : H t ∈ closedBall z₀ R := by
        change e (γ t) ∈ closedBall z₀ R
        rw [← hvγ,e.right_inv (hT _ hv)]
        exact hv
      have hNear := hγ.1.continuousAt.eventually (e.open_source.mem_nhds hSrc)
      have hEq : F =ᶠ[𝓝 t] χ ∘ H := hNear.mono (fun s hs => ite_eq_left hs)
      have hRead := group_curve_speed_readout Γ γ hγ p t hSrc
      have hHD : ContDiffAt ℝ 1 H t := hRead.1
      have hDer := ((hχ.differentiable (by norm_num) (H t)).hasFDerivAt).comp t
        (hHD.differentiableAt (by norm_num)).hasFDerivAt
      refine ⟨(hχ.contDiffAt.comp t hHD).congr_of_eventuallyEq hEq,?_⟩
      rw [← fderiv_apply_one_eq_deriv,hEq.fderiv_eq,hDer.fderiv]
      calc
        _ ≤ ‖fderiv ℝ χ (H t)‖ * ‖fderiv ℝ H t 1‖ := (fderiv ℝ χ (H t)).le_opNorm _
        _ ≤ K * ‖fderiv ℝ H t 1‖ := mul_le_mul_of_nonneg_right
          ((hMax hHt).trans (le_max_right _ _)) (norm_nonneg _)
        _ = C * (Real.sqrt m * ‖fderiv ℝ H t 1‖) := by
          dsimp only [C]
          field_simp [(Real.sqrt_pos.mpr hm).ne']
        _ ≤ _ := by
          rw [hRead.2]
          gcongr
          exact hW _ hHt
    · have hNear := hγ.1.continuousAt.eventually (hQ.isOpen_compl.mem_nhds ht)
      have hEq : F =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
        filter_upwards [hNear] with s hs
        by_cases hSrc : γ s ∈ e.source
        · have hNot : H s ∉ closedBall z₀ R := fun h => hs ⟨_,h,e.left_inv hSrc⟩
          have hZero := χ.zero_of_le_dist (show R ≤ dist (H s) z₀ from
            (not_le.mp (fun h => hNot (mem_closedBall.mpr h))).le)
          exact (ite_eq_left hSrc).trans hZero
        · exact ite_eq_right hSrc
      refine ⟨contDiffAt_const.congr_of_eventuallyEq hEq,?_⟩
      rw [hEq.deriv_eq,deriv_const,norm_zero]
      exact mul_nonneg hC.le (group_curveSpeed_nonneg Γ γ t)
  have hSmooth : ContDiff ℝ 1 F := contDiff_iff_contDiffAt.mpr (fun t => (hAt t).1)
  have hF₀ : F 0 = 1 := by
    change (if γ 0 ∈ e.source then χ (e (γ 0)) else 0) = _
    rw [h₀,ite_eq_left (mem_chart_source ℂ p)]
    exact χ.one_of_mem_closedBall (mem_closedBall_self (half_pos hR).le)
  have hF₁ : F 1 = 0 := by
    by_cases hs : γ 1 ∈ e.source
    · have hn : H 1 ∉ closedBall z₀ R := fun h => h₁ ⟨_,h,e.left_inv hs⟩
      exact (ite_eq_left hs).trans (χ.zero_of_le_dist (show R ≤ dist (H 1) z₀ from
        (not_le.mp (fun h => hn (mem_closedBall.mpr h))).le))
    · exact ite_eq_right hs
  have hint : IntervalIntegrable (deriv F) volume 0 1 :=
    hSmooth.continuous_deriv_one.intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_deriv_eq_sub
    (f := F) (a := (0:ℝ)) (b := 1) (fun t _ => hSmooth.differentiable (by norm_num) t) hint
  have hBase := intervalIntegral.norm_integral_le_integral_norm (f := deriv F) (μ := volume) zero_le_one
  rw [hFTC,hF₀,hF₁,zero_sub,norm_neg,norm_one] at hBase
  have hBound : (1 : ℝ) ≤ C * ∫ t in (0 : ℝ)..1, curveSpeed W γ t := by
    rw [← intervalIntegral.integral_const_mul]
    exact hBase.trans (intervalIntegral.integral_mono_on zero_le_one
      (hSmooth.continuous_deriv_one.norm.intervalIntegrable _ _)
      ((group_curveSpeed_continuous Γ γ hγ).const_mul C |>.intervalIntegrable _ _)
      (fun t _ => (hAt t).2))
  rw [group_curveLength_eq_integral Γ γ hγ]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hBound))

private theorem group_chart_bounds_near (p : FilledPoint Γ) (S : Set (FilledPoint Γ)) (hS : S ∈ 𝓝 p) :
    ∃ R m M : ℝ, 0 < R ∧ 0 < m ∧ 0 < M ∧
      ∀ z ∈ closedBall (chartAt ℂ p p) R,
        z ∈ (chartAt ℂ p).target ∧ (chartAt ℂ p).symm z ∈ S ∧
          m ≤ groupPointCoefficient Γ p z ∧ groupPointCoefficient Γ p z ≤ M := by
  let e := chartAt ℂ p
  let u := e p
  let w := groupPointCoefficient Γ p
  have he := mem_chart_source ℂ p
  have hu : u ∈ e.target := e.map_source he
  have hw := groupPointCoefficient_positive Γ p u hu
  have hC : ContinuousAt w u := ((groupPointCoefficient_smoothOn Γ p).contDiffAt
    (e.open_target.mem_nhds hu)).continuousAt
  have hInv : ContinuousAt e.symm u := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hu)
  have hQ : ∀ᶠ z in 𝓝 u, e.symm z ∈ S := by
    apply hInv.eventually
    rwa [e.left_inv he]
  have hWeight : ∀ᶠ z in 𝓝 u, w u/2 < w z ∧ w z < w u+1 :=
    hC.eventually (isOpen_Ioo.mem_nhds ⟨half_lt_self hw,lt_add_of_pos_right _ zero_lt_one⟩)
  have hTarget : ∀ᶠ z in 𝓝 u, z ∈ e.target := e.open_target.mem_nhds hu
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hTarget.and (hQ.and hWeight))
  refine ⟨r/2,w u/2,w u+1,half_pos hr,half_pos hw,by positivity,?_⟩
  intro z hz
  have h : z ∈ ball u r := mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self hr))
  obtain ⟨ht,hs,hm,hM⟩ := hBall h
  exact ⟨ht,hs,hm.le,hM.le⟩

/-- The literal path distance induces the original filled topology, on the
whole infinite source. This supplies the metric dictionary's neighborhood
clause without any compactness or comparison with a completed finite sphere. -/
theorem group_intrinsicEDist_hasBasis (p : FilledPoint Γ) :
    (𝓝 p).HasBasis (fun ε : ℝ≥0∞ => 0 < ε)
      (fun ε => {q : FilledPoint Γ | intrinsicEDist W p q < ε}) := by
  refine ⟨fun S => ?_⟩
  constructor
  · intro hS
    obtain ⟨R,m,M,hR,hm,hM,hB⟩ := group_chart_bounds_near Γ p S hS
    obtain ⟨C,hC,hExit⟩ := group_curve_exit_cost Γ p R m hR hm
      (fun z hz => (hB z hz).1) (fun z hz => (hB z hz).2.2.1)
    refine ⟨ENNReal.ofReal (1/C),ENNReal.ofReal_pos.mpr (one_div_pos.mpr hC),?_⟩
    intro q hq
    by_contra hnot
    have hOutside : q ∉ (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) R := by
      rintro ⟨z,hz,rfl⟩
      exact hnot (hB z hz).2.1
    have hLower : ENNReal.ofReal (1/C) ≤ intrinsicEDist W p q := by
      refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun h₀ => le_iInf fun h₁ => ?_
      exact hExit γ hγ h₀ (h₁.symm ▸ hOutside)
    exact (not_lt_of_ge hLower) hq
  · rintro ⟨ε,hε,hSub⟩
    let e := chartAt ℂ p
    let u := e p
    obtain ⟨R,m,M,hR,hm,hM,hB⟩ := group_chart_bounds_near Γ p univ univ_mem
    let η := min ε 1
    have hη : 0 < η := lt_min hε zero_lt_one
    have hηfin : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    let δ := η.toReal / 2
    have hδ : 0 < δ := half_pos (ENNReal.toReal_pos hη.ne' hηfin)
    have hδε : ENNReal.ofReal δ < ε := by
      have hh : ENNReal.ofReal δ < ENNReal.ofReal η.toReal :=
        ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hη.ne' hηfin) |>.mpr
          (half_lt_self (ENNReal.toReal_pos hη.ne' hηfin))
      rw [ENNReal.ofReal_toReal hηfin] at hh
      exact hh.trans_le (min_le_left _ _)
    let r := min R (δ/(Real.sqrt M+1))
    have hr : 0 < r := lt_min hR (div_pos hδ (by positivity))
    have he := mem_chart_source ℂ p
    have hU : ∀ᶠ q in 𝓝 p, e q ∈ ball u r :=
      (e.continuousOn.continuousAt (e.open_source.mem_nhds he)).eventually (ball_mem_nhds u hr)
    filter_upwards [e.open_source.mem_nhds he,hU] with q hq hNear
    apply hSub
    have hz : e q ∈ closedBall u R := mem_closedBall.mpr ((mem_ball.mp hNear).le.trans (min_le_left _ _))
    have hChord := group_intrinsicEDist_le_chart_chord Γ p u (e q) R M
      (fun z hz => (hB z hz).1) (fun z hz => (hB z hz).2.2.2) hz
    rw [e.left_inv he,e.left_inv hq] at hChord
    have hNorm : ‖e q-u‖ ≤ δ/(Real.sqrt M+1) := by
      have h := (mem_ball.mp hNear).le.trans (min_le_right _ _)
      simpa only [dist_eq_norm] using h
    have hp : Real.sqrt M * ‖e q-u‖ ≤ δ := by
      have hh := (le_div_iff₀ (show 0 < Real.sqrt M+1 by positivity)).mp hNorm
      nlinarith [norm_nonneg (e q-u),Real.sqrt_nonneg M]
    exact hChord.trans_lt ((ENNReal.ofReal_le_ofReal hp).trans_lt hδε)

end WP.V5.Spectral.ActualFilledNormal
