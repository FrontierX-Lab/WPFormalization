import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.EmbeddedBandMultiplicity
import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.QuantitativeCuspExhaustion
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.SmoothEigenspan
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.RightZeroMeanAtlas
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ZeroMeanAtlasTail
import Papers.WP.Proof.Spectral.OriginalRayleigh.Actual

/-! The true embedded eigenspan keeps a fixed proportion of its mass in
one original quotient ball whose radius grows logarithmically with energy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal ContDiff

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Spectral.OperatorFormCore PartialSpectral
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm WP.V5.Stage1.DenseCuspZero
open WP.V5.DenseSpectral.ActualDualEnergy WP.V5.Spectral.OriginalRayleigh
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (closedDifferentialGraph Γ))
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

local notation "A" => laplacian Γ hG
local notation "μ" => ActualPDE.surfaceArea Γ

omit [IsFiniteMeasure μ] in
/-- The original spectral Rayleigh estimate for every linear combination
of actual modes in the closed embedded band. -/
theorem embeddedBandSpace_graph_energy_le (R : ℝ) (p : embeddedBandSpace Γ hG R) :
    (inner ℂ (p.val : ActualOperator.H Γ) (A p.val)).re ≤ (R+1)*‖(p.val : ActualOperator.H Γ)‖^2 := by
  by_cases hp : p.val = 0
  · simp [hp]
  · exact (realEigenspan_energy_lt A (laplacian_selfAdjoint Γ hG)
      (embeddedBandEnergies Γ hG R) (R+1)
      (fun β hβ => (hβ.1.2).trans_lt (lt_add_one R)) p.property hp).le

/-- The exact original low and high angular separation implies that every
vector in a bounded embedded eigenspan retains half its full mass inside
the displayed logarithmic quotient ball. -/
theorem exists_embeddedBand_log_ball_mass_lower :
    ∃ D M : ℝ, 0 ≤ D ∧ 1 ≤ M ∧ ∀ R : ℝ, 1/4 ≤ R →
      ∀ p : embeddedBandSpace Γ hG R,
        (1/2 : ℝ)*‖(p.val : ActualOperator.H Γ)‖^2 ≤
          ‖quotientL2Restrict Γ
            (closedBall (OrbitSurface.projection Γ UpperHalfPlane.I) (D+Real.log (M*(R+1))))
            (p.val : ActualOperator.H Γ)‖^2 := by
  classical
  have hf : OrbitSurface.area Γ univ ≠ ⊤ := measure_ne_top μ _
  let C := Cusps.canonicalCuspAtlas Γ hf
  obtain ⟨D,hD,hBall⟩ := Cusps.quotient_ball_compl_subset_raised_cusp_strips Γ C UpperHalfPlane.I
  obtain ⟨B,hB⟩ := (finite_range C.height).bddAbove
  let T := 1/(2*Real.sinh (1/4))
  let M := max (max B T) 1 + 1
  have hM : 1 ≤ M := (le_max_right (max B T) 1).trans (le_add_of_nonneg_right zero_le_one)
  have hTM : T < M := (le_max_right B T).trans_lt
    ((le_max_left (max B T) 1).trans_lt (lt_add_one _))
  have hCM (j : Fin C.count) : C.height j < M :=
    (hB (mem_range_self j)).trans_lt ((le_max_left B T).trans_lt
      ((le_max_left (max B T) 1).trans_lt (lt_add_one _)))
  refine ⟨D,M,hD,hM,fun R hR p => ?_⟩
  let Y := M*(R+1)
  have hR₁ : 1 ≤ R+1 := by linarith only [hR]
  have hYM : M ≤ Y := le_mul_of_one_le_right (zero_le_one.trans hM) hR₁
  have hY₁ : 1 ≤ Y := hM.trans hYM
  have hY : 0 < Y := zero_lt_one.trans_le hY₁
  have hTY : T < Y := hTM.trans_le hYM
  have hCY (j : Fin C.count) : C.height j < Y := (hCM j).trans_le hYM
  let K := closedBall (OrbitSurface.projection Γ UpperHalfPlane.I) (D+Real.log Y)
  let S := embeddedBandEnergies Γ hG R
  let u := actualEigenspanRepresentative Γ hG S p
  obtain ⟨v,hu,hv,huP,hvP,hΔ⟩ := actualEigenspanRepresentative_spec Γ hG S p
  have huP' : hu.2.toLp u = (p.val : ActualOperator.H Γ) := huP
  have hGpair := embeddedBandSpace_graph_energy_le Γ hG R p
  have hEnergy : weakEnergy Γ u ≤ ENNReal.ofReal ((R+1)*‖(p.val : ActualOperator.H Γ)‖^2) := by
    have he := ApprovedClassical.actual_form_dictionary Γ hG u hu.2
    rw [← he,huP',source_energy_eq_domain_inner]
    exact ENNReal.ofReal_le_ofReal hGpair
  have hMeans : HasZeroTailMeans C Y⁻¹ u := by
    have hP := original_embedded_eigenspan_le_zero_mean Γ C hG hf S (fun _ h => h.1.1) Y hTY p.property
    change (p.val : ActualOperator.H Γ) ∈ originalZeroMeanAtlasSubspace Γ C hf Y hTY at hP
    apply (mem_original_zero_mean_atlas_subspace_iff Γ C hf Y⁻¹ (by simpa only [inv_inv] using hTY)
      u hu.2).mp
    simpa only [inv_inv,huP'] using hP
  have hCover : Kᶜ ⊆ originalAtlasDeepTails Γ C Y :=
    hBall Y hY₁ (fun _ => Y) (fun j => le_mul_of_one_le_right hY.le (le_max_right _ _))
  have huSq : Integrable (fun z => ‖u z‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have hWeakTail := original_atlas_zero_mean_tail_mass_le Γ C Y⁻¹ (inv_pos.mpr hY)
    (by simpa only [inv_inv] using hTY) (by simpa only [inv_inv] using hCY) hG hu.2
    (hEnergy.trans_lt ENNReal.ofReal_lt_top) hMeans
  have hFactor : Y⁻¹ ^2/(4*Real.pi^2)*(R+1) ≤ 1/2 := by
    have hRY : R+1 ≤ Y := le_mul_of_one_le_left (by linarith only [hR₁]) hM
    have hYS : Y ≤ Y^2 := by nlinarith only [mul_le_mul_of_nonneg_right hY₁ hY.le]
    have hπ : 2 ≤ 4*Real.pi^2 := by nlinarith [Real.pi_gt_three]
    have hD : 0 < 4*Real.pi^2 * Y^2 := by positivity
    rw [show Y⁻¹ ^2/(4*Real.pi^2)*(R+1) = (R+1)/(4*Real.pi^2*Y^2) by
      field_simp [hY.ne',Real.pi_ne_zero],div_le_iff₀ hD]
    have he := mul_le_mul_of_nonneg_right hπ (sq_nonneg Y)
    linarith only [hRY,hYS,he]
  have hTail : (∫ z in Kᶜ, ‖u z‖^2 ∂μ) ≤ (1/2 : ℝ)*‖(p.val : ActualOperator.H Γ)‖^2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_integral_eq_lintegral_ofReal huSq.integrableOn (ae_of_all _ fun _ => sq_nonneg _)]
    change squareMass u Kᶜ ≤ _
    calc
      _ ≤ squareMass u (originalAtlasDeepTails Γ C Y) :=
        lintegral_mono' (Measure.restrict_mono hCover le_rfl) le_rfl
      _ ≤ ENNReal.ofReal (Y⁻¹ ^2/(4*Real.pi^2))*weakEnergy Γ u := by
        simpa only [inv_inv] using hWeakTail
      _ ≤ ENNReal.ofReal (Y⁻¹ ^2/(4*Real.pi^2)) *
          ENNReal.ofReal ((R+1)*‖(p.val : ActualOperator.H Γ)‖^2) := mul_le_mul' le_rfl hEnergy
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hFactor (sq_nonneg _))
  have hK : IsClosed K := isClosed_closedBall
  have hSplit := integral_add_compl hK.measurableSet huSq
  have hMain : ‖quotientL2Restrict Γ K (p.val : ActualOperator.H Γ)‖^2 = ∫ z in K, ‖u z‖^2 ∂μ := by
    rw [← huP',quotientL2Restrict_toLp Γ K hu.2,complexLp_norm_sq_eq_integral]
  have hNorm := complexLp_norm_sq_eq_integral hu.2
  rw [huP'] at hNorm
  change (∫ z in K, ‖u z‖^2 ∂μ) + (∫ z in Kᶜ, ‖u z‖^2 ∂μ) =
    ∫ z, ‖u z‖^2 ∂μ at hSplit
  change (1/2 : ℝ)*‖(p.val : ActualOperator.H Γ)‖^2 ≤ ‖quotientL2Restrict Γ K (p.val : ActualOperator.H Γ)‖^2
  linarith only [hTail,hSplit,hNorm,hMain]

end WP.V5.Task2.CriticalMoving.ActualOperator
