import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ZeroMeanAtlasCompact
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletFormGraph
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! The closed variational zero-mean form on the original quotient has
an injective compact mass map into the original complex L² space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

open Filter Set MeasureTheory Metric
open scoped MatrixGroups UpperHalfPlane ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.DenseCuspZero WP.V5.DenseSpectral.ActualDualEnergy

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "D" => closedCoreFormGraph (univ : Set (ActualPDE.Surface Γ))

/-- The literal mass inclusion of the closed original form on the whole quotient. -/
def originalCompleteFormMass : D →L[ℂ] ActualOperator.H Γ :=
  (coreZeroExtension (univ : Set Q)).toContinuousLinearMap.comp (coreFormProjection (univ : Set Q))

theorem original_complete_form_mass_injective
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ)) :
    Function.Injective (originalCompleteFormMass Γ) :=
  (coreZeroExtension (univ : Set Q)).injective.comp (coreFormProjection_injective univ hG)

/-- The original full closed form has a mass map with norm at most one. -/
theorem original_complete_form_mass_norm (x : D) :
    ‖originalCompleteFormMass Γ x‖≤‖x‖ := by
  change ‖coreZeroExtension univ (coreFormProjection univ x)‖ ≤ ‖x‖
  rw [(coreZeroExtension (univ : Set Q)).norm_map,coreFormProjection_apply]
  exact WithLp.norm_fst_le (CoreL2 (univ : Set Q)) (x : CoreFormAmbient (univ : Set Q))

/-- Lower semicontinuity bounds the actual closed energy by the recorded
first-derivative coordinate of the very same completed form point. -/
theorem original_complete_form_mass_energy_le
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ)) (x : D) :
    energy Γ hG (originalCompleteFormMass Γ x) ≤
      ENNReal.ofReal (‖(x : CoreFormAmbient (univ : Set Q)).snd‖^2) := by
  let M : Set Q := univ
  obtain ⟨p,hp,hpLim⟩ := exists_smoothCoreFormGraph_seq M x
  let L := (coreZeroExtension M).toContinuousLinearMap.comp (WithLp.fstL 2 ℂ (CoreL2 M) (CoreGradientL2 Γ))
  have hM : Tendsto (fun n => coreZeroExtension M (p n).fst) atTop (𝓝 (originalCompleteFormMass Γ x)) :=
    (L.continuous.tendsto _).comp hpLim
  have hE : Tendsto (fun n => energy Γ hG (coreZeroExtension M (p n).fst)) atTop
      (𝓝 (ENNReal.ofReal (‖(x : CoreFormAmbient M).snd‖^2))) := by
    have hExact (n : ℕ) := smoothCoreFormGraph_dual_energy M hG (hp n)
    simp_rw [hExact]
    apply ENNReal.tendsto_ofReal
    exact (((WithLp.continuous_snd 2 (CoreL2 M) (CoreGradientL2 Γ)).tendsto _).comp hpLim).norm.pow 2
  apply le_of_forall_gt
  intro c hc
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  have hClosed := (original_dual_energy_lowerSemicontinuous hG).isClosed_preimage b
  have hElem := hClosed.mem_of_tendsto hM ((hE.eventually (Iio_mem_nhds hb)).mono fun _ h => h.le)
  exact (show energy Γ hG (originalCompleteFormMass Γ x) ≤ b from hElem).trans_lt hbc

/-- The closed form vectors satisfying the literal physical zero-mode
constraints in every original cusp above a common height. -/
def originalZeroMeanAtlasForm (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (a : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a) : Submodule ℂ D :=
  (originalZeroMeanAtlasSubspace Γ C hArea a hDeep).comap (originalCompleteFormMass Γ).toLinearMap

theorem original_zero_mean_atlas_form_isClosed (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (a : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a) :
    IsClosed (originalZeroMeanAtlasForm Γ C hArea a hDeep : Set D) :=
  (original_zero_mean_atlas_subspace_isClosed Γ C hArea a hDeep).preimage (originalCompleteFormMass Γ).continuous

instance (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (a : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a) :
    CompleteSpace (originalZeroMeanAtlasForm Γ C hArea a hDeep) :=
  (original_zero_mean_atlas_form_isClosed Γ C hArea a hDeep).completeSpace_coe

/-- The original zero-mean form mass as a map into the original physical L². -/
def originalZeroMeanAtlasFormMass (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (a : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a) :
    originalZeroMeanAtlasForm Γ C hArea a hDeep →L[ℂ] ActualOperator.H Γ :=
  (originalCompleteFormMass Γ).comp (originalZeroMeanAtlasForm Γ C hArea a hDeep).subtypeL

theorem original_zero_mean_atlas_form_mass_injective
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (a : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a) :
    Function.Injective (originalZeroMeanAtlasFormMass Γ C hArea a hDeep) :=
  (original_complete_form_mass_injective Γ hG).comp Subtype.val_injective

/-- Compact mass for the actual zero-mean variational operator, measured in
the complete native quotient L² on the unchanged surface. -/
theorem original_zero_mean_atlas_form_mass_compact
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (a : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a) :
    IsCompactOperator (originalZeroMeanAtlasFormMass Γ C hArea a hDeep) := by
  let J := originalZeroMeanAtlasFormMass Γ C hArea a hDeep
  have hT : TotallyBounded (J '' closedBall 0 1) :=
    (totallyBounded_original_zero_mean_energy_ball Γ C hG hArea a hDeep).subset <| by
      rintro _ ⟨x,hx,rfl⟩
      have hX : ‖x‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hx
      have hY : ‖(x.val : CoreFormAmbient (univ : Set Q)).snd‖≤1 :=
        (WithLp.norm_snd_le (CoreL2 (univ : Set Q)) (x.val : CoreFormAmbient (univ : Set Q))).trans hX
      refine ⟨x.property,(original_complete_form_mass_norm Γ x.val).trans hX,?_⟩
      apply (original_complete_form_mass_energy_le Γ hG x.val).trans
      simpa using ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hY 2)
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap (by norm_num : (0:ℝ)<1)).mpr
    (isCompact_iff_totallyBounded_isComplete.mpr ⟨hT.closure,isClosed_closure.isComplete⟩)

#print axioms original_complete_form_mass_energy_le
#print axioms original_zero_mean_atlas_form_mass_compact

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
