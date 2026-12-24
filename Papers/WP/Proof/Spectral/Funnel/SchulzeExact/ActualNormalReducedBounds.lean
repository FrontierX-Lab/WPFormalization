import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedSandwich
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ClampedResolventMatrix

/-! The original reduced inverse and its fixed localization bracket
have uniform bounds on every compact waist/spectral range. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set InnerProductSpace
open scoped MatrixGroups UpperHalfPlane NNReal Topology CStarAlgebra

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Spectral.OperatorFormCore
open WP.V5.Spectral.ModelZeta WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

private theorem normal_source_model_energy_nonnegative (s : ℝ≥0) : 0 ≤ modelEnergy s.val := by
  rcases lt_or_eq_of_le s.property with h | h
  · exact (modelEnergy_positive s.val h).le
  · rw [← h,modelEnergy_at_zero]

private def normalSmallSpectralValue (s : ℝ≥0) : SmallSpectralValue :=
  ⟨modelEnergy s.val,normal_source_model_energy_nonnegative s,modelEnergy_below_quarter _⟩

private theorem normalSmallSpectralValue_continuous : Continuous normalSmallSpectralValue :=
  (literal_modelEnergy_continuous.comp continuous_subtype_val).subtype_mk _

private theorem normal_source_reference_spectrum (F : NormalSourceFamily) (s : ℝ≥0) :
    spectrum ℝ (normalSourceReferenceInverse F s) ⊆ InverseSpectrumInterval := by
  let A := normalSourceOperator F s
  let S := normalSourceReferenceInverse F s
  let _ := F.discrete s
  let _ := F.free s
  have hSelf := ActualOperator.laplacian_selfAdjoint (sourceGroup s) (F.graph s)
  have hClosed := ActualOperator.laplacian_isClosed (sourceGroup s) (F.graph s)
  have hPos := ActualOperator.laplacian_nonnegative (sourceGroup s) (F.graph s)
  obtain ⟨R,hR,_,_,hSpec⟩ := nonnegative_selfAdjoint_graph_shiftedInverse A hSelf hClosed hPos
  have hRes := (normalSourceReferenceInverse_spec F s).2.2.1
  have hEq : S = R := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨hy,he⟩ := hR y
    have h : A ⟨R y,hy⟩ - (-1:ℂ) • R y = y := by
      simpa only [neg_smul,one_smul,sub_neg_eq_add] using he
    have hL := partialResolvent_left A (-1) hRes ⟨R y,hy⟩
    rw [h] at hL
    exact hL
  change spectrum ℝ S ⊆ InverseSpectrumInterval
  rw [hEq]
  exact hSpec

private theorem continuous_reference_clamped_cfc {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : V →L[ℂ] V) (hS : IsSelfAdjoint S) (v : SmallSpectralValue) :
    Continuous (fun w : RightSpectralParameter => cfc (fun x : ℂ => clampedReducedWeight v w x.re) S) := by
  let G (w : RightSpectralParameter) (x : ℂ) := clampedReducedWeight v w x.re
  have hG : Continuous (fun p : RightSpectralParameter × ℂ => G p.1 p.2) := by
    let f (p : RightSpectralParameter × ℂ) : (SmallSpectralValue × RightSpectralParameter) × ℝ :=
      ((v,p.1),p.2.re)
    have hf : Continuous f := (continuous_const.prodMk continuous_fst).prodMk
      (Complex.continuous_re.comp continuous_snd)
    have hF := clampedReducedFactor_joint_continuous.comp hf
    exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_snd)).mul hF
  have hSlice (w : RightSpectralParameter) : Continuous (G w) :=
    (clampedReducedWeight v w).continuous.comp Complex.continuous_re
  let g (w : RightSpectralParameter) : C(spectrum ℂ S,ℂ) :=
    ⟨fun x => G w x.val,(hSlice w).comp continuous_subtype_val⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    let e (p : RightSpectralParameter × spectrum ℂ S) : RightSpectralParameter × ℂ :=
      (p.1,p.2.val)
    have he : Continuous e := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    exact hG.comp he
  have hForm (w : RightSpectralParameter) : cfc (G w) S = cfcHom hS.isStarNormal (g w) :=
    cfc_apply (G w) S hS.isStarNormal (hSlice w).continuousOn
  change Continuous (fun w => cfc (G w) S)
  exact ((cfcHom_continuous hS.isStarNormal).comp hg).congr (fun w => (hForm w).symm)

set_option maxHeartbeats 950000 in
-- The original and common functional calculi use the same concrete operator.
/-- The exact original reduced resolvent is the common clamped CFC
operator also at real spectral parameters. -/
theorem normal_source_reduced_resolvent_eq_clamped_cfc (F : NormalSourceFamily) (s : ℝ≥0)
    (z : RightSpectralParameter) :
    normalSourceReducedResolvent F s z.val = cfc (fun x : ℂ =>
      clampedReducedWeight (normalSmallSpectralValue s) z x.re) (normalSourceReferenceInverse F s) := by
  let A := normalSourceOperator F s
  let S := normalSourceReferenceInverse F s
  let P := normalSourcePoleProjection F s
  let Q := normalSourceReducedResolvent F s
  let v := modelEnergy s.val
  let _ := F.discrete s
  let _ := F.free s
  obtain ⟨hS,_,_,hLeft,hRight⟩ := normalSourceReferenceInverse_spec F s
  obtain ⟨hP,hPmem,hPfix,hQ,hQP⟩ := normalSourceReducedResolvent_spec F s
  have hRange := normal_source_reference_spectrum F s
  have hSmall (t : ℝ) (ht : t < 1/4) (he : IsEigenvalue A t) : t = v :=
    ((actual_normal_small_spectral_data F s).1 t ht).mp he
  have hSpec := shiftedInverse_spectrum_subset_quarter_or_pole A S hS hRight hLeft v
    (actual_normal_essentialRealSpectrum_subset_quarter F s) hSmall
  let G (w : RightSpectralParameter) (x : ℂ) := clampedReducedWeight (normalSmallSpectralValue s) w x.re
  have hCFC : Continuous (fun w : RightSpectralParameter => cfc (G w) S) :=
    continuous_reference_clamped_cfc S hS (normalSmallSpectralValue s)
  have hQCont : Continuous (fun w : RightSpectralParameter => Q w.val) :=
    continuousOn_iff_continuous_domRestrict.mp hQ.continuousOn
  have hEq : EqOn (fun w : RightSpectralParameter => Q w.val)
      (fun w : RightSpectralParameter => cfc (G w) S) {w | w.val.im ≠ 0} := by
    intro w hw
    let β := w.val*(1-w.val)
    have hIm : β.im ≠ 0 := fun he => hw ((right_spectral_parameter_real_iff _ w.property).mp he)
    have hNo : β ≠ (v : ℂ) := fun he => hIm (by rw [he,Complex.ofReal_im])
    have hRes := actual_laplacian_has_nonreal_resolvent (sourceGroup s) (F.graph s) β hIm
    have he := clampedReducedFactor_cfc_eq_projected_resolvent A S hS hRange hRight hLeft v
      (normal_source_model_energy_nonnegative s) (modelEnergy_below_quarter _) hSpec
      P hP hPmem hPfix w.val w.property hRes
    exact (hQP w.val w.property hNo).1.trans he.symm
  exact hEq.closure hQCont hCFC (rightSpectralParameter_nonreal_dense z)

/-- Orthogonality and exactness on the actual small eigenspace make the
fixed pole projection contractive. -/
theorem normal_source_pole_projection_norm_le_one (F : NormalSourceFamily) (s : ℝ≥0) :
    ‖normalSourcePoleProjection F s‖ ≤ 1 := by
  let P := normalSourcePoleProjection F s
  obtain ⟨hP,hMem,hFix,_,_⟩ := normalSourceReducedResolvent_spec F s
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖P x‖ ≤ 1*‖x‖
  rw [one_mul]
  by_cases h : P x = 0
  · simpa only [h,norm_zero] using norm_nonneg x
  have hHis : ‖P x‖^2 = (inner ℂ (P x) x).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (P x),← ContinuousLinearMap.adjoint_inner_left,
      hP.adjoint_eq,hFix _ (hMem x)]
    rfl
  have hLe := hHis.trans_le ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr h)).mp
  simpa only [pow_two,mul_comm] using hLe

set_option maxHeartbeats 750000 in
-- Elaborate the compact common spectral calculus and actual graph operators.
/-- A compact original waist interval and compact spectral range give
one uniform norm bound for the exact middle of the localized trace. -/
theorem exists_norm_bound_normal_source_reduced_middle (F : NormalSourceFamily)
    (S : Set ℝ≥0) (Z : Set RightSpectralParameter) (hS : IsCompact S) (hZ : IsCompact Z) :
    ∃ C ≥ (0 : ℝ), ∀ s ∈ S, ∀ z ∈ Z, ‖normalSourceReducedMiddle F s z.val‖ ≤ C := by
  let E := (ℝ≥0 × RightSpectralParameter) × InverseSpectrumInterval
  let W (p : E) := clampedReducedWeight (normalSmallSpectralValue p.1.1) p.1.2 p.2.val
  have hW : Continuous W := by
    have h₂ : Continuous (fun p : E => p.2.val) := continuous_subtype_val.comp continuous_snd
    let f (p : E) : (SmallSpectralValue × RightSpectralParameter) × ℝ :=
      ((normalSmallSpectralValue p.1.1,p.1.2),p.2.val)
    have hf : Continuous f :=
      ((normalSmallSpectralValue_continuous.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk h₂
    have h := clampedReducedFactor_joint_continuous.comp hf
    exact (Complex.continuous_ofReal.comp h₂).mul h
  let K : Set E := (S ×ˢ Z) ×ˢ univ
  have hK : IsCompact K := (hS.prod hZ).prod isCompact_univ
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hW.continuousOn
  let C₀ := max C 0
  have hQBound (s : ℝ≥0) (hs : s ∈ S) (z : RightSpectralParameter) (hz : z ∈ Z) :
      ‖normalSourceReducedResolvent F s z.val‖ ≤ C₀ := by
    rw [normal_source_reduced_resolvent_eq_clamped_cfc F s z]
    apply norm_cfc_le (le_max_right _ _)
    intro x hx
    have hsSa := (normalSourceReferenceInverse_spec F s).1
    have hxR := hsSa.spectrumRestricts.apply_mem hx
    let t : InverseSpectrumInterval := ⟨x.re,normal_source_reference_spectrum F s hxR⟩
    exact (hC ((s,z),t) ⟨⟨hs,hz⟩,mem_univ _⟩).trans (le_max_left _ _)
  let δ (z : RightSpectralParameter) := z.val*(1-z.val)+1
  have hδ : Continuous δ := by unfold δ; fun_prop
  obtain ⟨D,hD⟩ := hZ.exists_bound_of_continuousOn hδ.continuousOn
  let B := max D 0
  have hB : 0 ≤ B := le_max_right _ _
  let M := B + B^2*C₀ + (5/4+B)
  refine ⟨M,by dsimp only [M,C₀]; positivity,?_⟩
  intro s hs z hz
  have hD' : ‖δ z‖ ≤ B := (hD z hz).trans (le_max_left _ _)
  have hv : ‖((modelEnergy s.val : ℝ) : ℂ)+1‖ ≤ (5/4 : ℝ) := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (normal_source_model_energy_nonnegative s) zero_le_one)]
    linarith [modelEnergy_below_quarter s.val]
  have hQ := hQBound s hs z hz
  have hP := normal_source_pole_projection_norm_le_one F s
  change ‖δ z • 1 + (δ z)^2 • normalSourceReducedResolvent F s z.val -
    (((modelEnergy s.val : ℝ) : ℂ)+1+δ z) • normalSourcePoleProjection F s‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_smul]
    have hOne : ‖(1 : normalSourceHilbert F s →L[ℂ] normalSourceHilbert F s)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖x‖ ≤ 1 * ‖x‖
      rw [one_mul]
    calc
      _ ≤ ‖δ z‖ * 1 := mul_le_mul_of_nonneg_left hOne (norm_nonneg _)
      _ ≤ B := by simpa only [mul_one] using hD'
  · rw [norm_smul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hD' 2) hQ (norm_nonneg _) (sq_nonneg _)
  · rw [norm_smul]
    have hCoeff := (norm_add_le ((modelEnergy s.val : ℂ)+1) (δ z)).trans (add_le_add hv hD')
    simpa only [mul_one] using mul_le_mul hCoeff hP (norm_nonneg _) (by positivity : 0 ≤ 5/4+B)

end WP.V5.Spectral.SchulzeExact
