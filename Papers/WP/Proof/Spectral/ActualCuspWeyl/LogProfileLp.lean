import Papers.WP.Proof.Spectral.ActualCuspWeyl.LogProfileOperator
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area

/-! Norm and orthogonality on the original quotient L², retaining the same
half-open cusp period. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal ContDiff

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification WP.Analysis
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator (complexLp_norm_sq_eq_integral)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
variable (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)

include hγ hFrame

/-- Actual profiles preserve subtraction and scalar multiplication. -/
theorem actualUnitCuspLogProfile_sub_smul (f g : ℝ → ℂ) (a : ℂ) :
    actualUnitCuspLogProfile Γ P (fun t => g t - a • f t) =
      fun q => actualUnitCuspLogProfile Γ P g q - a • actualUnitCuspLogProfile Γ P f q := by
  funext q
  by_cases hq : q ∈ range (unitCuspPeriodProjection Γ P)
  · obtain ⟨z, rfl⟩ := hq
    simp only [actualUnitCuspLogProfile_on_period Γ P γ hγ hFrame, logHeightProfile, smul_sub]
    rw [smul_comm (Real.exp ((1 / 2 : ℝ) * Real.log (z : ℍ).im))]
  · simp only [actualUnitCuspLogProfile, Function.extend_apply' _ _ q hq, Pi.zero_apply,
      smul_zero, sub_zero]

/-- The original (L^2) norm of a positive-height profile is its exact
flat-logarithmic norm on the whole real line. -/
theorem actualUnitCuspLogProfile_lp_norm_sq
    (f : ℝ → ℂ) (hf : Measurable f) (hSup : tsupport f ⊆ Ioi 0)
    (hu : MemLp (actualUnitCuspLogProfile Γ P f) 2 (ActualPDE.surfaceArea Γ)) :
    ENNReal.ofReal (‖hu.toLp _‖ ^ 2) = ∫⁻ t : ℝ, ENNReal.ofReal (‖f t‖ ^ 2) := by
  let u := actualUnitCuspLogProfile Γ P f
  let V := OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 1)
  have huM := measurable_actualUnitCuspLogProfile Γ P γ hγ hFrame f hf
  have hV : MeasurableSet V := by
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul P
    have hS : MeasurableSet (e '' horoballStrip 1 1) :=
      e.measurableEmbedding.measurableSet_image.mpr (measurableSet_horoballStrip 1 1)
    exact hS.image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn
      (actual_unit_cusp_period_injective Γ P γ hγ hFrame)
  have hOutside (q : OrbitSurface Γ) (hq : q ∉ V) : u q = 0 := by
    apply Function.extend_apply'
    rintro ⟨z, rfl⟩
    exact hq ⟨P • (z : ℍ), ⟨z, z.2, rfl⟩, rfl⟩
  have hRead (x : ℝ) (_hx : x ∈ Ico (0 : ℝ) 1) (t : ℝ) (ht : 0 < t) :
      u (OrbitSurface.projection Γ (P • horizontalCoordinates.symm (x,t))) =
        Real.exp (t / 2) • f t := by
    have hH : 1 < (horizontalCoordinates.symm (x,t)).im := Real.one_lt_exp_iff.mpr ht
    rw [show u = actualUnitCuspLogProfile Γ P f from rfl,
      actualUnitCuspLogProfile_on_horoball Γ P γ hγ hFrame f _ hH]
    change Real.exp ((1 / 2 : ℝ) * Real.log (Real.exp t)) • f (Real.log (Real.exp t)) = _
    rw [Real.log_exp, show (1 / 2 : ℝ) * t = t / 2 by ring]
  have hMap := actual_unit_cusp_lintegral_sq_logHeightProfile Γ P γ hγ hFrame hf huM hRead
  have hInt : Integrable (fun q => ‖u q‖ ^ 2) (ActualPDE.surfaceArea Γ) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hPos : 0 ≤ᵐ[ActualPDE.surfaceArea Γ] (fun q => ‖u q‖ ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hMass : ENNReal.ofReal (‖hu.toLp u‖ ^ 2) =
      ∫⁻ q, ENNReal.ofReal (‖u q‖ ^ 2) ∂ActualPDE.surfaceArea Γ := by
    rw [complexLp_norm_sq_eq_integral hu, integral_eq_lintegral_of_nonneg_ae hPos hInt.1,
      ENNReal.ofReal_toReal ((hasFiniteIntegral_iff_ofReal hPos).mp hInt.2).ne]
  rw [hMass]
  change (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2) ∂OrbitSurface.area Γ) = _
  calc
    _ = ∫⁻ x in V, ENNReal.ofReal (‖u x‖ ^ 2) ∂OrbitSurface.area Γ := by
      rw [← lintegral_indicator hV]
      apply lintegral_congr
      intro q
      by_cases hq : q ∈ V
      · rw [indicator_of_mem hq]
      · rw [hOutside q hq, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
          ENNReal.ofReal_zero, indicator_of_notMem hq]
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖f t‖ ^ 2) := hMap
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht]
      · have hF : f t = 0 := notMem_support.mp (fun h => ht (hSup (subset_closure h)))
        rw [indicator_of_notMem ht, hF, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
          ENNReal.ofReal_zero]

/-- Disjoint log-height envelopes are orthogonal in the actual quotient. -/
theorem inner_toLp_actualUnitCuspLogProfiles_eq_zero
    {f g : ℝ → ℂ} (hfg : Disjoint (Function.support f) (Function.support g))
    (hf : MemLp (actualUnitCuspLogProfile Γ P f) 2 (ActualPDE.surfaceArea Γ))
    (hg : MemLp (actualUnitCuspLogProfile Γ P g) 2 (ActualPDE.surfaceArea Γ)) :
    inner ℂ (hf.toLp _) (hg.toLp _) = 0 := by
  rw [MeasureTheory.L2.inner_def, ← integral_zero]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with q hF hG
  rw [hF, hG]
  by_cases hq : q ∈ range (unitCuspPeriodProjection Γ P)
  · obtain ⟨z, rfl⟩ := hq
    simp only [actualUnitCuspLogProfile_on_period Γ P γ hγ hFrame, logHeightProfile]
    by_cases hFz : Real.log (z : ℍ).im ∈ Function.support f
    · have hg₀ := notMem_support.mp (disjoint_left.mp hfg hFz)
      simp [hg₀]
    · have hf₀ := notMem_support.mp hFz
      simp [hf₀]
  · simp only [actualUnitCuspLogProfile, Function.extend_apply' _ _ q hq, Pi.zero_apply, inner_zero_left]


variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The compact graph pair gives a vector in the true operator domain and
its literal action in the same original L². -/
theorem exists_actualUnitCuspLogProfile_in_laplacian
    (hGraph : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (f : ℝ → ℂ) (hfSmooth : ContDiff ℝ ∞ f) (hf : HasCompactSupport f)
    (hSup : tsupport f ⊆ Ioi 0) :
    let A := ActualOperator.laplacian Γ hGraph
    ∃ u : A.domain, ∃ hu : MemLp (actualUnitCuspLogProfile Γ P f) 2 (ActualPDE.surfaceArea Γ),
    ∃ hv : MemLp (actualUnitCuspLogProfile Γ P (logCuspProfileLaplacian f)) 2
          (ActualPDE.surfaceArea Γ),
      (u : ActualOperator.H Γ) = hu.toLp _ ∧ A u = hv.toLp _ := by
  intro A
  obtain ⟨hu, hv, hPair⟩ :=
    actualUnitCuspLogProfile_mem_compactCorePairs Γ P γ hγ hFrame f hfSmooth hf hSup
  have hClosed : (hu.toLp _, hv.toLp _) ∈ ActualOperator.closedDifferentialGraph Γ :=
    (Submodule.le_topologicalClosure _) (Submodule.subset_span hPair)
  have hA : (hu.toLp _, hv.toLp _) ∈ A.graph := by
    rw [show A.graph = ActualOperator.closedDifferentialGraph Γ from
      ActualOperator.laplacian_graph Γ hGraph]
    exact hClosed
  obtain ⟨u, hU, hV⟩ := A.mem_graph_iff.mp hA
  exact ⟨u, hu, hv, hU, hV⟩

omit [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] in
/-- The actual Hilbert-space residual is again the same lifted logarithmic
profile, read at the exact original spectral parameter. -/
theorem actualUnitCuspLogProfile_toLp_sub_smul
    {f g : ℝ → ℂ} (a : ℂ)
    (hf : MemLp (actualUnitCuspLogProfile Γ P f) 2 (ActualPDE.surfaceArea Γ))
    (hg : MemLp (actualUnitCuspLogProfile Γ P g) 2 (ActualPDE.surfaceArea Γ)) :
    ∃ h : MemLp (actualUnitCuspLogProfile Γ P (fun t => g t - a • f t)) 2
        (ActualPDE.surfaceArea Γ),
      h.toLp _ = hg.toLp _ - a • hf.toLp _ := by
  have hR := hg.sub (hf.const_smul a)
  have hEq : actualUnitCuspLogProfile Γ P (fun t => g t - a • f t) =
      actualUnitCuspLogProfile Γ P g - a • actualUnitCuspLogProfile Γ P f :=
    actualUnitCuspLogProfile_sub_smul Γ P γ hγ hFrame f g a
  have h : MemLp (actualUnitCuspLogProfile Γ P (fun t => g t - a • f t)) 2
      (ActualPDE.surfaceArea Γ) := by rw [hEq]; exact hR
  refine ⟨h, ?_⟩
  rw [show h.toLp _ = hR.toLp _ from MemLp.toLp_congr _ _ (EventuallyEq.of_eq hEq),
    MemLp.toLp_sub hg (hf.const_smul a), MemLp.toLp_const_smul a hf]

end WP.Geometry.HyperbolicCusps
