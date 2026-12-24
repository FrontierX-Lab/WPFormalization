import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenSphericalOperator

/-! Compact-test matrix coefficients of the original Green transform. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups InnerProductSpace ContDiff
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving WP.V5.AmbientSpectral

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "H" => ActualPDE.L2Space l.group
local notation "qArea" => ActualPDE.surfaceArea l.group
local notation "rArea" => (volume.restrict (Ioi (0 : ℝ)))
local notation "A" => originalNativeAngularMean Γ l
local notation "S" => originalNativeSphericalAverage Γ l

set_option maxHeartbeats 350000 in
/-- Compact physical tests read the same matrix coefficients from the
original spherical Green operator and its pointwise angular integral. -/
theorem original_green_spherical_operator_inner (s : ℝ) (hs : 1 < s)
    (u v : Q → ℂ) (hu : Continuous u) (hv : Continuous v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (hU : MemLp u 2 qArea) (hV : MemLp v 2 qArea)
    (M : ℝ) (hM : ∀ q, ‖u q‖ ≤ M) :
    inner ℂ (hV.toLp v) (originalGreenSphericalOperator Γ l s hs (hU.toLp u)) =
      ∫ q, inner ℂ (v q) (∫ r, freeHyperbolicGreenWeight s r • A r u q ∂rArea) ∂qArea := by
  let w := freeHyperbolicGreenWeight s
  let X (r : ℝ) := S r (hU.toLp u)
  let F (r : ℝ) (q : Q) := w r • inner ℂ (v q) (A r u q)
  let ell := (innerSL ℂ (hV.toLp v)).restrictScalars ℝ
  have hw := free_hyperbolic_green_weight_integrable s hs
  have hAJoint := originalNativeAngularMean_continuous_joint Γ l u hu M hM
  have hA (r : ℝ) : Continuous (A r u) := by
    change Continuous ((fun p : ℝ × Q => A p.1 u p.2) ∘ (fun q : Q => (r,q)))
    exact hAJoint.comp (continuous_const.prodMk continuous_id)
  have hAq (q : Q) : Continuous (fun r : ℝ => A r u q) := by
    change Continuous ((fun p : ℝ × Q => A p.1 u p.2) ∘ (fun r : ℝ => (r,q)))
    exact hAJoint.comp (continuous_id.prodMk continuous_const)
  have hBound (r : ℝ) (q : Q) : ‖A r u q‖ ≤ M := by
    letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
    obtain ⟨z,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group q
    rw [originalNativeAngularMean_projection]
    simpa using norm_integral_le_of_norm_le_const (μ := rotationAngleLaw)
      (Filter.Eventually.of_forall (fun θ => hM
        (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (modelFrame (z, θ) •
          WP.Geometry.HyperbolicModel.Axial.axis r))))
  have hInner (r : ℝ) : inner ℂ (hV.toLp v) (X r) =
      ∫ q, inner ℂ (v q) (A r u q) ∂qArea := by
    have hAint : MemLp (A r u) 2 qArea :=
      (hA r).memLp_of_hasCompactSupport (originalNativeAngularMean_hasCompactSupport Γ l r u hcu)
    have hOp : X r = hAint.toLp (A r u) :=
      originalNativeSphericalAverage_toLp Γ l r u hu M hM hU hAint
    rw [hOp,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hV.coeFn_toLp,hAint.coeFn_toLp] with q hq hv'
    exact congrArg₂ (inner ℂ) hq hv'
  have hIntV : Integrable v qArea := hv.integrable_of_hasCompactSupport hcv
  have hMeas : AEStronglyMeasurable (Function.uncurry F) (Measure.prod rArea qArea) := by
    have hMw := hw.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := rArea) (ν := qArea))
    exact hMw.smul ((hv.comp continuous_snd).inner hAJoint).aestronglyMeasurable
  have hFint : Integrable (Function.uncurry F) (Measure.prod rArea qArea) := by
    apply (hw.norm.mul_prod (hIntV.norm.mul_const M)).mono' hMeas
    exact ae_of_all _ (fun p => by
      change ‖w p.1 • inner ℂ (v p.2) (A p.1 u p.2)‖ ≤ ‖w p.1‖ * (‖v p.2‖ * M)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hBound p.1 p.2) (norm_nonneg _)))
        (norm_nonneg _))
  have hRowInt (q : Q) : Integrable (fun r => w r • A r u q) rArea := by
    apply (hw.norm.mul_const M).mono' (hw.aestronglyMeasurable.smul (hAq q).aestronglyMeasurable)
    exact ae_of_all _ (fun r => by
      change ‖w r • A r u q‖ ≤ ‖w r‖ * M
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hBound r q) (norm_nonneg _))
  change ell (originalGreenSphericalOperator Γ l s hs (hU.toLp u)) = _
  rw [original_green_spherical_operator_apply]
  calc
    _ = ∫ r, w r • inner ℂ (hV.toLp v) (X r) ∂rArea := by
      rw [← ell.integral_comp_comm (original_green_spherical_path_integrable Γ l s hs (hU.toLp u))]
      simp only [w,X,map_smul,ell,ContinuousLinearMap.coe_restrictScalars',innerSL_apply_apply]
    _ = ∫ r, ∫ q, F r q ∂qArea ∂rArea := by simp_rw [hInner,← integral_smul,F]
    _ = ∫ q, ∫ r, F r q ∂rArea ∂qArea := integral_integral_swap hFint
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro q
      let ellq := (innerSL ℂ (v q)).restrictScalars ℝ
      simpa only [ellq,F,map_smul,ContinuousLinearMap.coe_restrictScalars',innerSL_apply_apply] using
        ellq.integral_comp_comm (hRowInt q)

end WP.V5.Spectral.SchulzeExact
