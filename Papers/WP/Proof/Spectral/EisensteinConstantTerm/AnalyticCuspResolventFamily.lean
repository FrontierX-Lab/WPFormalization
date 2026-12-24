import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticActualCuspForce
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticPartialResolvent
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ParametricResolvent

/-! The exact compact cusp forcing is entire in the original L² space.
Applying the genuine bounded inverse gives an analytic outgoing remainder. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Filter MeasureTheory
open scoped Topology ContDiff MatrixGroups UpperHalfPlane BoundedContinuousFunction

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

private theorem bounded_of_height_band {T : ℝ} {f : ℝ → ℂ} (hf : Continuous f)
    (hOut : ∀ y ∉ Icc T (T+1), f y = 0) : ∃ R ≥ 0, ∀ y, ‖f y‖ ≤ R := by
  obtain ⟨R,hR⟩ := (isCompact_Icc.image hf.norm).bddAbove
  refine ⟨max R 0,le_max_right _ _,fun y => ?_⟩
  by_cases hy : y ∈ Icc T (T+1)
  · exact (hR (mem_image_of_mem (fun z => ‖f z‖) hy)).trans (le_max_left _ _)
  · rw [hOut y hy,norm_zero]
    exact le_max_right _ _

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

/-- In finite actual quotient area the literal compact-defect representatives
are the values of one entire L²-valued map, including the critical line. -/
theorem exists_entire_actual_cusp_force (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    {T : ℝ} (hT : C.height j < T) :
    ∃ F : ℂ → ActualOperator.H Γ,
      (∀ s : ℂ, AnalyticAt ℂ F s) ∧ ∀ s : ℂ,
        (F s : ActualPDE.Surface Γ → ℂ) =ᵐ[ActualPDE.surfaceArea Γ] explicitActualCuspForce Γ C j s T := by
  have : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨hArea.lt_top⟩
  let τ := (C.height j+T)/2
  have hτ : C.height j < τ := by dsimp [τ]; linarith
  have hτT : τ < T := by dsimp [τ]; linarith
  have hT0 : 0<T := (C.height_pos j).trans hT
  let a := incomingCuspDefectConstant T
  let b := incomingCuspDefectLinear T
  have ha := incomingCuspDefectConstant_continuous T
  have hb := incomingCuspDefectLinear_continuous T
  have haOut (y : ℝ) (hy : y ∉ Icc T (T+1)) : a y = 0 := (incomingCuspDefect_coefficients_zero_outside hy).1
  have hbOut (y : ℝ) (hy : y ∉ Icc T (T+1)) : b y = 0 := (incomingCuspDefect_coefficients_zero_outside hy).2
  have hSh (y : ℝ) (hy : y≤τ) : y ∉ Icc T (T+1) :=
    fun hb => (not_le_of_gt (hy.trans_lt hτT)) hb.1
  have ha0 (y : ℝ) (hy : y≤τ) := haOut y (hSh y hy)
  have hb0 (y : ℝ) (hy : y≤τ) := hbOut y (hSh y hy)
  obtain ⟨Ra,hRa,haBound⟩ := bounded_of_height_band ha haOut
  obtain ⟨Rb,hRb,hbBound⟩ := bounded_of_height_band hb hbOut
  let cap (y : ℝ) := min (T+1) (max T y)
  let rise (y : ℝ) := Real.smoothTransition ((y-τ)/(T-τ))
  let ell (y : ℝ) : ℂ := ((rise y*Real.log (cap y) : ℝ) : ℂ)
  have hCap (y : ℝ) : cap y ∈ Icc T (T+1) :=
    ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  have hPos (y : ℝ) : 0 < cap y := hT0.trans_le (hCap y).1
  have hL (y : ℝ) (hy : y ∈ Icc T (T+1)) : ell y = (Real.log y : ℂ) := by
    have hOne : 1 ≤ (y-τ)/(T-τ) := (le_div_iff₀ (sub_pos.mpr hτT)).mpr (by linarith [hy.1])
    simp only [ell,rise,Real.smoothTransition.one_of_one_le hOne,one_mul,cap,
      max_eq_right hy.1,min_eq_right hy.2]
  have hl0 (y : ℝ) (hy : y≤τ) : ell y = 0 := by
    simp [ell,rise,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (sub_nonneg.mpr hτT.le))]
  have hCapC : Continuous cap := continuous_const.min (continuous_const.max continuous_id)
  have hRise : Continuous rise := Real.smoothTransition.continuous.comp
    ((continuous_id.sub continuous_const).div_const _)
  have hLog : Continuous (fun y => Real.log (cap y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (Real.continuousAt_log (hPos y).ne').comp hCapC.continuousAt
  have hEllC : Continuous ell := Complex.continuous_ofReal.comp (hRise.mul hLog)
  let R := max |Real.log T| |Real.log (T+1)|
  have hR : 0≤R := (abs_nonneg _).trans (le_max_left _ _)
  have hEllBound (y : ℝ) : ‖ell y‖ ≤ R := by
    have hLower := Real.log_le_log hT0 (hCap y).1
    have hUpper := Real.log_le_log (hPos y) (hCap y).2
    have hAbs : |Real.log (cap y)| ≤ R := abs_le.mpr
      ⟨by linarith [(le_max_left |Real.log T| |Real.log (T+1)|),neg_abs_le (Real.log T)],
        hUpper.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    change ‖((rise y*Real.log (cap y) : ℝ) : ℂ)‖ ≤ R
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans hAbs
  let A := boundedActualCuspProfile Γ C j a τ Ra hτ hRa ha0 ha haBound
  let B := boundedActualCuspProfile Γ C j b τ Rb hτ hRb hb0 hb hbBound
  let L := boundedActualCuspProfile Γ C j ell τ R hτ hR hl0 hEllC hEllBound
  let K (s : ℂ) := (A+s • B)*NormedSpace.exp (s • L)
  let F (s : ℂ) := BoundedContinuousFunction.toLp 2 (ActualPDE.surfaceArea Γ) ℂ (K s)
  refine ⟨F,actual_L2_polynomial_exponential_analytic Γ A B L,fun s => ?_⟩
  have hRadial (y : ℝ) : (a y+s*b y)*Complex.exp (s*ell y) = incomingCuspRadialDefect s T y := by
    by_cases hy : y ∈ Icc T (T+1)
    · simp only [hL y hy,incomingCuspRadialDefect,complexLogHeightWave,a,b]
    · simp [incomingCuspRadialDefect,←show a = incomingCuspDefectConstant T from rfl,
        ←show b = incomingCuspDefectLinear T from rfl,haOut y hy,hbOut y hy]
  have hPoint (x : ActualPDE.Surface Γ) : K s x = explicitActualCuspForce Γ C j s T x := by
    have h := boundedActualCuspProfile_polynomial_exponential_value Γ C j a b ell τ Ra Rb R
      hτ hRa hRb hR ha0 hb0 hl0 ha hb hEllC haBound hbBound hEllBound s x
    change K s x = _ at h
    rw [h]
    simp_rw [hRadial,explicitActualCuspForce]
  exact (BoundedContinuousFunction.coeFn_toLp (𝕜 := ℂ) 2 (ActualPDE.surfaceArea Γ) (K s)).trans
    (ae_of_all _ hPoint)

/-- The exact outgoing L² remainder of the actual cutoff construction varies
analytically wherever the unbounded quotient operator has the resolvent. -/
theorem actual_resolvent_remainder_analyticAt
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (F : ℂ → ActualOperator.H Γ) (s₀ : ℂ) (hF : AnalyticAt ℂ F s₀)
    (hS : IsResolventAt (laplacian Γ hG) (s₀*(1-s₀))) :
    AnalyticAt ℂ (fun s : ℂ => -(partialResolvent (laplacian Γ hG) (s*(1-s)) (F s))) s₀ := by
  let V := ActualOperator.H Γ
  let A := laplacian Γ hG
  have hParameter : AnalyticAt ℂ (fun s : ℂ => s*(1-s)) s₀ :=
    analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
  have hR : AnalyticAt ℂ (fun s : ℂ => partialResolvent A (s*(1-s))) s₀ :=
    (partialResolvent_analyticAt A (s₀*(1-s₀)) hS).comp (f := fun s : ℂ => s*(1-s)) hParameter
  let M : (V →L[ℂ] V) →L[ℂ] V →L[ℂ] V := ContinuousLinearMap.id ℂ (V →L[ℂ] V)
  have hEval : AnalyticAt ℂ (fun p : (V →L[ℂ] V) × V => p.1 p.2)
      (partialResolvent A (s₀*(1-s₀)),F s₀) := M.analyticAt_bilinear _
  exact (hEval.comp₂ hR hF).neg

/-- The outgoing remainder of a smooth normalized wave is exactly the
negative genuine resolvent applied to the same compact forcing. -/
theorem actual_resolvent_remainder_eq_of_smooth
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) {T : ℝ} (hT : C.height j < T)
    (s : ℂ) (hS : IsResolventAt (laplacian Γ hG) (s*(1-s)))
    (F : ActualOperator.H Γ)
    (hFae : (F : ActualPDE.Surface Γ → ℂ) =ᵐ[ActualPDE.surfaceArea Γ] explicitActualCuspForce Γ C j s T)
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (huE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z))
    (hLp : MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ)) :
    hLp.toLp (u-originalIncomingCuspWave Γ C j s T) =
      -(partialResolvent (laplacian Γ hG) (s*(1-s)) F) := by
  let A := laplacian Γ hG
  let eigenvalue := s*(1-s)
  let b := originalIncomingCuspWave Γ C j s T
  let w := u-b
  let source := explicitActualCuspForce Γ C j s T
  have hB := original_incoming_cusp_wave_smooth Γ C j s hT
  have hLift : ActualPDE.zeroExtendedLift Γ w =
      ActualPDE.zeroExtendedLift Γ u - ActualPDE.zeroExtendedLift Γ b := by
    funext z
    by_cases hz : 0 < z.im <;> simp [w,ActualPDE.zeroExtendedLift,hz]
  have hw : ActualPDE.IsSmoothSquareIntegrable Γ w := by
    refine ⟨?_,hLp⟩
    rw [hLift]
    exact hu.sub hB
  have hSrc : MemLp source 2 (ActualPDE.surfaceArea Γ) :=
    (memLp_congr_ae hFae.symm).mpr (Lp.memLp (F))
  have hSrcClass : hSrc.toLp source = F := Lp.ext (hSrc.coeFn_toLp.trans hFae.symm)
  let v := eigenvalue • w-source
  have hv : MemLp v 2 (ActualPDE.surfaceArea Γ) := (hLp.const_smul eigenvalue).sub hSrc
  have hP (z : ℍ) : ActualPDE.positiveHyperbolicExpression Γ w z = v (OrbitSurface.projection Γ z) := by
    have hz : (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := z.im_pos
    have hn := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz
    have hu₂ : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) :=
      ((hu z hz).contDiffAt hn).of_le (by simp)
    have hb₂ : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ b) (z : ℂ) :=
      ((hB z hz).contDiffAt hn).of_le (by simp)
    have hDiff : ActualPDE.positiveHyperbolicExpression Γ w z =
        ActualPDE.positiveHyperbolicExpression Γ u z - ActualPDE.positiveHyperbolicExpression Γ b z := by
      simp only [ActualPDE.positiveHyperbolicExpression,hLift,hu₂.laplacian_sub hb₂,mul_sub]
    have hSrcPoint := explicit_actual_cusp_force_eq_defect Γ C j s hT z
    rw [hDiff,huE]
    change _ = eigenvalue*(u (OrbitSurface.projection Γ z)-b (OrbitSurface.projection Γ z))-
      source (OrbitSurface.projection Γ z)
    change ActualPDE.positiveHyperbolicExpression Γ b z - eigenvalue*b (OrbitSurface.projection Γ z) =
      source (OrbitSurface.projection Γ z) at hSrcPoint
    rw [←hSrcPoint]
    ring
  have hpGraph := actual_smooth_pair_mem_closed_laplacian_graph Γ hG w v hw hv hP
  change (hLp.toLp w,hv.toLp v) ∈ A.graph at hpGraph
  obtain ⟨x,hX,hY⟩ := A.mem_graph_iff.mp hpGraph
  have hAx : A x = eigenvalue • hLp.toLp w-F := by
    rw [show A x=hv.toLp v from hY]
    rw [MemLp.toLp_sub (hLp.const_smul eigenvalue) hSrc,MemLp.toLp_const_smul,hSrcClass]
  have hR := partialResolvent_left A eigenvalue hS x
  change (x : ActualOperator.H Γ) = hLp.toLp w at hX
  rw [hAx,hX,sub_sub_cancel_left,map_neg] at hR
  exact hR.symm

/-- One analytic L² family gives the actual outgoing remainder for every
smooth wave with the prescribed incoming normalization at a resolvent point. -/
theorem exists_analytic_actual_resolvent_remainder_family
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) {T : ℝ} (hT : C.height j < T) :
    ∃ W : ℂ → ActualOperator.H Γ,
      (∀ s, IsResolventAt (laplacian Γ hG) (s*(1-s)) → AnalyticAt ℂ W s) ∧
      ∀ (s : ℂ), IsResolventAt (laplacian Γ hG) (s*(1-s)) →
        ∀ (u : ActualPDE.Surface Γ → ℂ),
          ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet →
          (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z)) →
          ∀ hLp : MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ),
            hLp.toLp (u-originalIncomingCuspWave Γ C j s T) = W s := by
  obtain ⟨F,hF,hFae⟩ := exists_entire_actual_cusp_force Γ C j hArea hT
  let A := laplacian Γ hG
  let W (s : ℂ) := -(partialResolvent A (s*(1-s)) (F s))
  refine ⟨W,fun s hS => actual_resolvent_remainder_analyticAt Γ hG F s (hF s) hS,?_⟩
  intro s hS u hu huE hLp
  exact actual_resolvent_remainder_eq_of_smooth Γ C j hG hT s hS (F s) (hFae s) u hu huE hLp

#print axioms exists_entire_actual_cusp_force
#print axioms actual_resolvent_remainder_analyticAt
#print axioms actual_resolvent_remainder_eq_of_smooth
#print axioms exists_analytic_actual_resolvent_remainder_family

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
