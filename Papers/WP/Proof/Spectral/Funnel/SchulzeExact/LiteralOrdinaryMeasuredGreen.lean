import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralMarkedMeasuredGreen
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSourceCuspCatalogue

/-! Both original ordinary cusps use the same complete unit-width
measured model throughout the actual moving family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel Axial AxisClassification WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.FunnelWaistBorel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FunnelSmoothFamily

/-- The exact original angular and reciprocal-height position for an
ordinary cusp, also at the zero waist. -/
def literalOrdinaryMeasuredPoint (s : ℝ≥0) (i : Fin 2) (p : ℝ × ℝ) : ℍ :=
  originalOrdinaryCuspFrame s i • UpperHalfPlane.ofComplex ⟨p.2,p.1⁻¹⟩

/-- The genuine moving width-one cusp quotient uses the fixed
positive reciprocal-height area and angular period. -/
theorem actual_literal_ordinary_measured_period (s : ℝ≥0) (i : Fin 2)
    [DiscreteTopology (Subgroup.zpowers ((originalOrdinaryCuspPrimitive s i).val : SL(2,ℝ)))]
    [IsCancelSMul (Subgroup.zpowers ((originalOrdinaryCuspPrimitive s i).val : SL(2,ℝ))) ℍ] :
    let H := Subgroup.zpowers ((originalOrdinaryCuspPrimitive s i).val : SL(2,ℝ))
    MeasurePreserving (OrbitSurface.projection H ∘ literalOrdinaryMeasuredPoint s i)
      fixedPositiveCuspPeriodArea (OrbitSurface.area H) :=
  actual_original_unit_cusp_fixed_period_area _ _ (Or.inl (original_ordinary_cusp_frame_period_one s i))

/-- The actual ordinary cusp kernel uses the exact same zero-waist
row as the marked limit, in its own original smoothly moving frame. -/
theorem actual_literal_ordinary_measured_green_row (s : ℝ≥0) (i : Fin 2)
    (z : ℂ) (a b t v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let H := Subgroup.zpowers ((originalOrdinaryCuspPrimitive s i).val : SL(2,ℝ))
    let q := OrbitSurface.projection H ∘ literalOrdinaryMeasuredPoint s i
    orbitHyperbolicGreenKernel H z (q (b,v)) (q (a,t)) =
      pinchingSeparatedGreenRow z 0 a b (t-v) := by
  dsimp only
  rw [orbit_hyperbolic_green_kernel_symm]
  have h := actual_zero_pinching_green_row (originalOrdinaryCuspPrimitive s i).val
    (originalOrdinaryCuspFrame s i) 1 (Or.inl rfl)
    (Or.inl (original_ordinary_cusp_frame_period_one s i)) z a b t v ha hb
  have h₀ : UpperHalfPlane.ofComplex (⟨t,a⁻¹⟩ : ℂ) = originalCuspAreaPoint a t ha :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (inv_pos.mpr ha)
  have h₁ : UpperHalfPlane.ofComplex (⟨v,b⁻¹⟩ : ℂ) = originalCuspAreaPoint b v hb :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (inv_pos.mpr hb)
  simpa only [Function.comp_apply,literalOrdinaryMeasuredPoint,h₀,h₁] using h

private theorem continuous_literal_ordinary_frame (i : Fin 2) :
    Continuous (fun s : ℝ≥0 => originalOrdinaryCuspFrame s i) := by
  have h : Continuous (fun s : ℝ≥0 => Real.log (2*Real.cosh ((s : ℝ)/4))) := by
    apply Real.continuousOn_log.comp_continuous
    · exact (Real.continuous_cosh.comp (continuous_subtype_val.div_const _)).const_mul _
    · intro s
      exact (mul_pos (by norm_num) (Real.cosh_pos _)).ne'
  have hD : Continuous (fun s : ℝ≥0 => firstCuspFrame (2*Real.cosh ((s : ℝ)/4))) := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun s : ℝ≥0 => (firstCuspFrame (2*Real.cosh ((s : ℝ)/4))).val)
    simp only [firstCuspFrame_matrix]
    apply continuous_matrix
    intro j k
    fin_cases j <;> fin_cases k
    · exact Real.continuous_exp.comp (h.div_const 2)
    · exact continuous_const
    · exact continuous_const
    · exact (Real.continuous_exp.comp (h.div_const 2)).inv₀ (fun _ => Real.exp_ne_zero _)
  fin_cases i
  · exact hD
  · exact hD.const_mul _

/-- The actual ordinary width-one charts are jointly continuous on
each positive reciprocal-height band. -/
theorem continuousOn_literalOrdinaryMeasuredPoint (i : Fin 2) :
    ContinuousOn (fun p : ℝ≥0 × (ℝ × ℝ) => literalOrdinaryMeasuredPoint p.1 i p.2)
      {p | 0 < p.2.1} := by
  let D : Set (ℝ≥0 × (ℝ × ℝ)) := {p | 0 < p.2.1}
  have hA : ContinuousOn (fun p : ℝ≥0 × (ℝ × ℝ) => p.2.1⁻¹) D :=
    ((continuous_fst.comp continuous_snd).continuousOn).inv₀ (fun p hp =>
      (show 0 < p.2.1 from hp).ne')
  have hZ : ContinuousOn (fun p : ℝ≥0 × (ℝ × ℝ) => (⟨p.2.2,p.2.1⁻¹⟩ : ℂ)) D :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      ((continuous_snd.comp continuous_snd).continuousOn.prodMk hA)
  have hOf : ContinuousOn UpperHalfPlane.ofComplex UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    exact (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) hz).continuousAt.continuousWithinAt
  exact ((continuous_literal_ordinary_frame i).comp continuous_fst).continuousOn.smul
    (hOf.comp hZ (fun p hp => by
      change 0 < p.2.1⁻¹
      exact inv_pos.mpr hp))

/-- The complete measured signed chart restricts on retained positive
area to the same actual moving model through the endpoint. -/
theorem continuousOn_literalMarkedMeasuredPoint_retained :
    ContinuousOn (fun p : ℝ≥0 × (ℝ × ℝ) => literalMarkedMeasuredPoint p.1 p.2)
      {p | 0 < p.2.1} := by
  let D : Set (ℝ≥0 × (ℝ × ℝ)) := {p | 0 < p.2.1}
  let toStable (p : D) : {p : ℝ × ℝ × ℝ // 0 ≤ p.1 ∧ 0 < p.2.1} :=
    ⟨(p.val.1,p.val.2),p.val.1.property,p.property⟩
  have hC : Continuous toStable := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val : Continuous (fun s : ℝ≥0 => (s : ℝ))).comp
      (continuous_fst.comp (continuous_subtype_val : Continuous (fun p : D => p.val)))).prodMk
      (continuous_snd.comp continuous_subtype_val)
  change ContinuousOn _ D
  rw [continuousOn_iff_continuous_domRestrict]
  apply (continuous_literal_pinching_world_point.comp hC).congr
  intro p
  change literalPinchingWorldPoint p.val.1 p.val.2.1 p.val.2.2 p.val.1.property p.property =
    literalMarkedMeasuredPoint p.val.1 p.val.2
  have hEq (s : ℝ≥0) (a t : ℝ) (ha : 0 < a) :
      literalMarkedMeasuredPoint s (a,t) = literalPinchingWorldPoint s a t s.property ha := by
    by_cases h : 0 < s.val
    · have hP : literalMarkedMeasuredPoint s (a,t) = literalPositivePinchingPoint s h a t :=
        dite_eq_left h
      exact hP.trans (literal_positive_pinching_point_eq_stable _ h _ _ ha)
    · have h₀ : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt h) s.property)
      subst s
      have hP : literalMarkedMeasuredPoint 0 (a,t) =
          literalPinchingEndpointFrame • UpperHalfPlane.ofComplex ⟨t,a⁻¹⟩ :=
        dite_eq_right (show ¬ 0 < ((0 : ℝ≥0) : ℝ) by norm_num)
      have hQ : literalPinchingWorldPoint ((0 : ℝ≥0) : ℝ) a t (0 : ℝ≥0).property ha =
          literalPinchingEndpointFrame • (⟨⟨t,a⁻¹⟩,inv_pos.mpr ha⟩ : ℍ) :=
        literal_pinching_world_point_zero a t ha
      rw [hP,hQ,UpperHalfPlane.ofComplex_apply_of_im_pos (inv_pos.mpr ha)]
  exact (hEq p.val.1 p.val.2.1 p.val.2.2 p.property).symm

end WP.V5.Spectral.SchulzeExact
