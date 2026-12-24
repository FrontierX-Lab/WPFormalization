import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualHyperbolicOrbitalRow
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalAverage


noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace MatrixGroups Pointwise UpperHalfPlane
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicDirichlet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.DetectorProof
open WP.V5.Task2.CriticalMoving

namespace WP.V5.AmbientSpectral

section Original

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "qArea" => ActualPDE.surfaceArea l.group
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

private theorem originalNativeAngularMean_bound (u : Q → ℂ) (M : ℝ)
    (hBound : ∀ q : Q, ‖u q‖ ≤ M) (t : ℝ) (q : Q) :
    ‖originalNativeAngularMean Γ l t u q‖ ≤ M := by
  letI : IsProbabilityMeasure rotationAngleLaw := rotationAngleLaw_isProbability
  obtain ⟨z, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group q
  rw [originalNativeAngularMean_projection]
  simpa using norm_integral_le_of_norm_le_const (μ := rotationAngleLaw)
    (Filter.Eventually.of_forall (fun θ => hBound (π (modelFrame (z, θ) • axis t))))

set_option maxHeartbeats 500000 in
/-- On bounded continuous representatives in the original physical `L²`,
the weighted spherical path has exactly the matrix coefficient of the
original full periodized Abel kernel. -/
theorem originalNativeSphericalAverage_weighted_inner_eq_full_kernel [IsFiniteMeasure qArea]
    (f : ℝ → ℝ) (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hEven : Function.Even f)
    {T : ℝ} (hT : 0 ≤ T) (hf : ∀ t > T, f t = 0)
    (u v : Q → ℂ) (hu : Continuous u) (hv : Continuous v)
    (M N : ℝ) (hMu : ∀ q : Q, ‖u q‖ ≤ M) (hNv : ∀ q : Q, ‖v q‖ ≤ N)
    (hU : MemLp u 2 qArea) (hV : MemLp v 2 qArea)
    (hTime : ContinuousOn (fun t => originalNativeSphericalAverage Γ l t (hU.toLp u)) (Ici 0)) :
    inner ℂ (hV.toLp v)
      (∫ t in (0 : ℝ)..T, actualAbelRadialWeight f t • originalNativeSphericalAverage Γ l t (hU.toLp u)) =
      ∫ q : Q, inner ℂ (v q) (∫ q' : Q, (orbitAbelKernel l.group f q q' : ℂ) * u q' ∂qArea) ∂qArea := by
  let w := actualAbelRadialWeight f
  let A := fun t => originalNativeAngularMean Γ l t u
  let S := fun t => originalNativeSphericalAverage Γ l t (hU.toLp u)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let K (t : ℝ) (q : Q) := w t • inner ℂ (v q) (A t q)
  let Kfull (q : Q) := ∫ q' : Q, (orbitAbelKernel l.group f q q' : ℂ) * u q' ∂qArea
  letI : IsFiniteMeasure ν :=
    show IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 T)) from inferInstance
  have hA : Continuous fun p : ℝ × Q => A p.1 p.2 :=
    originalNativeAngularMean_continuous_joint Γ l u hu M hMu
  have hAq (q : Q) : Continuous (fun t => A t q) := by
    change Continuous ((fun p : ℝ × Q => A p.1 p.2) ∘ fun t : ℝ => (t, q))
    exact hA.comp (continuous_id.prodMk continuous_const)
  have hAt (t : ℝ) : Continuous (A t) := by
    change Continuous ((fun p : ℝ × Q => A p.1 p.2) ∘ fun q : Q => (t, q))
    exact hA.comp (continuous_const.prodMk continuous_id)
  have hMA (t : ℝ) (q : Q) : ‖A t q‖ ≤ M := originalNativeAngularMean_bound Γ l u M hMu t q
  have hLpA (t : ℝ) : MemLp (A t) 2 qArea :=
    MemLp.of_bound (hAt t).aestronglyMeasurable M (Filter.Eventually.of_forall (hMA t))
  have hRep (t : ℝ) : S t =ᵐ[qArea] A t := by
    change ⇑(S t) =ᵐ[qArea] A t
    rw [show S t = (hLpA t).toLp (A t) from
      originalNativeSphericalAverage_toLp Γ l t u hu M hMu hU (hLpA t)]
    exact (hLpA t).coeFn_toLp
  have hInner (t : ℝ) : inner ℂ (hV.toLp v) (S t) = ∫ q : Q, inner ℂ (v q) (A t q) ∂qArea := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hV.coeFn_toLp, hRep t] with q hq₁ hq₂
    rw [hq₁, hq₂]
  have hw : ContinuousOn w (Ici 0) := (continuous_const.mul Real.continuous_sinh).continuousOn.mul
    (radialKernel_continuousOn_physical f hSmooth hEven T hT hf)
  have hKmeas : Measurable (Function.uncurry K) := by
    have hwM : Measurable w :=
      (continuous_const.mul Real.continuous_sinh).measurable.mul (actual_radialKernel_measurable f hSmooth)
    have hv' : Continuous (fun p : ℝ × Q => v p.2) := hv.comp continuous_snd
    change Measurable (fun p : ℝ × Q => w p.1 • inner ℂ (v p.2) (A p.1 p.2))
    exact (hwM.comp measurable_fst).smul ((hv'.inner hA).measurable)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.mono (fun _ ht => ht.1) : ContinuousOn w (Icc 0 T))
  have hB0 : 0 ≤ B := (norm_nonneg (w 0)).trans (hB 0 ⟨le_rfl, hT⟩)
  have hN0 : 0 ≤ N := (norm_nonneg (v (π UpperHalfPlane.I))).trans (hNv _)
  have hKint : Integrable (Function.uncurry K) (ν.prod qArea) := by
    apply (integrable_const (B * (N * M))).mono' hKmeas.aestronglyMeasurable
    have hGood : ∀ᵐ p ∂ν.prod qArea, p.1 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    refine hGood.mono fun p hp => ?_
    change ‖w p.1 • inner ℂ (v p.2) (A p.1 p.2)‖ ≤ B * (N * M)
    rw [norm_smul]
    exact mul_le_mul (hB p.1 ⟨hp.1.le, hp.2⟩)
      ((norm_inner_le_norm _ _).trans (mul_le_mul (hNv _) (hMA _ _) (norm_nonneg _) hN0))
      (norm_nonneg _) hB0
  have hVint : IntervalIntegrable (fun t => w t • S t) volume 0 T :=
    ((hw.smul hTime).mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT
  have hRow (q : Q) : (∫ t in (0 : ℝ)..T, w t • A t q) = Kfull q := by
    obtain ⟨z, rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group q
    exact originalNativeAngularMean_weighted_eq_orbitAbelKernel Γ l f hSmooth hEven hT hf u hu z
  let ell := (innerSL ℂ (hV.toLp v)).restrictScalars ℝ
  change ell (∫ t in (0 : ℝ)..T, w t • S t) = ∫ q : Q, inner ℂ (v q) (Kfull q) ∂qArea
  calc
    _ = ∫ t in (0 : ℝ)..T, w t • inner ℂ (hV.toLp v) (S t) := by
      rw [← ell.intervalIntegral_comp_comm hVint]
      simp only [map_smul, ell, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]
    _ = ∫ t, ∫ q, K t q ∂qArea ∂ν := by
      simp_rw [intervalIntegral.integral_of_le hT, hInner, ← integral_smul, K]
      rfl
    _ = ∫ q, ∫ t, K t q ∂ν ∂qArea := integral_integral_swap hKint
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall (fun q => ?_)
      let ellq := (innerSL ℂ (v q)).restrictScalars ℝ
      have hI : IntervalIntegrable (fun t => w t • A t q) volume 0 T :=
        ((hw.smul (hAq q).continuousOn).mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT
      change (∫ t in Ioc 0 T, w t • ellq (A t q)) = ellq (Kfull q)
      rw [← hRow q, ← intervalIntegral.integral_of_le hT]
      simpa only [map_smul] using ellq.intervalIntegral_comp_comm hI

end Original

end WP.V5.AmbientSpectral
