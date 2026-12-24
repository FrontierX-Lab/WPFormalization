import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactWeightGreenOperator
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRegularizedGreenContinuity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalRelativeRegularTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicModelGreen

/-! The original complete cyclic model has the exact continuous Abel
Green difference on every compactly weighted original L² vector. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped NNReal UpperHalfPlane MatrixGroups ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.ActualOperator
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Spectral.ModelZeta

/-- The prescribed exact initial Abel value gives a continuous signed
Green kernel on every genuine complete original model. -/
theorem continuous_actual_abel_green_kernel_of_original_group
    (H : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let c := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
    Continuous (Function.uncurry
      (orbitRegularizedGreenDifferenceKernel H (originalInitialGreenDifferenceProfile r w c))) := by
  intro c
  let D := OrbitSurface.isOpenQuotientMap_projection H
  have hP := continuousOn_original_initial_green_abel_profile r w hr hw
  have h := (actual_regularized_green_lift_continuous_of_profile H r w hr hw c hP).1
  exact (D.prodMap D).isQuotientMap.continuous_iff.mpr (by
    simpa only [Function.comp_def,Function.uncurry,Prod.map,
      orbit_regularized_green_difference_projection,originalInitialGreenDifferenceProfile] using h)

set_option maxHeartbeats 1200000 in
-- The exact cyclic model and its auxiliary presentation represent the same native group.
/-- The exact initial real cyclic resolvent difference is represented
by its prescribed signed Green kernel on every compactly weighted
original model vector. -/
theorem actual_cyclic_compact_weight_green_operator
    (H : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (g : SL(2, ℝ)) (hH : H = Subgroup.zpowers g)
    (hG : GraphSingleValued (closedDifferentialGraph H))
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (ψ : OrbitSurface H → ℝ) (hψ : Continuous ψ) (hψK : HasCompactSupport ψ)
    (J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H) (hJ : J.adjoint = J)
    (hRead : ∀ f : ActualPDE.L2Space H, J f =ᵐ[OrbitSurface.area H] fun x => (ψ x : ℂ) * f x) :
    let A := laplacian H hG
    let R := partialResolvent A ((r : ℂ) * (1 - (r : ℂ))) -
      partialResolvent A ((w : ℂ) * (1 - (w : ℂ)))
    let c := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
    let K := orbitRegularizedGreenDifferenceKernel H (originalInitialGreenDifferenceProfile r w c)
    ∀ f : ActualPDE.L2Space H, J (R (J f)) =ᵐ[OrbitSurface.area H]
      fun x => ∫ y, (ψ x : ℂ) * K x y * (ψ y : ℂ) * f y ∂OrbitSurface.area H := by
  dsimp only
  obtain ⟨Γ,l,hl,_⟩ := WP.Spectral.RelativeGeodesic.exists_surface_group_with_original_free_matrix_deck H
  cases hl
  let A := laplacian l.group hG
  let c := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
  let K := orbitRegularizedGreenDifferenceKernel l.group (originalInitialGreenDifferenceProfile r w c)
  let ν := OrbitSurface.area l.group
  let R := partialResolvent A ((r : ℂ) * (1 - (r : ℂ))) -
    partialResolvent A ((w : ℂ) * (1 - (w : ℂ)))
  have hK : Continuous (Function.uncurry K) :=
    continuous_actual_abel_green_kernel_of_original_group l.group r w hr hw
  apply actual_compact_weight_kernel_operator_of_pairing l.group R K hK _ ψ hψ hψK J hJ hRead
  intro u v hu hv huK hvK M hM
  have hR (a : ℝ) (ha : 1 < a) : originalGreenSphericalOperator Γ l a ha =
      partialResolvent A ((a : ℂ) * (1 - (a : ℂ))) := by
    let β := (a : ℂ) * (1 - (a : ℂ))
    have ha' : (a : ℂ) ∈ rightHalfPlane (1 / 2) := by
      change (1 / 2 : ℝ) < (a : ℂ).re
      rw [Complex.ofReal_re]
      linarith only [ha]
    have hβ : β = -((a : ℂ) * ((a : ℂ) - 1)) := by dsimp only [β]; ring
    have hRes := actual_cyclic_model_isResolventAt l.group g hH hG (a : ℂ) ha'
    have hCoeff : (a : ℂ) * ((a : ℂ) - 1) = -β := by rw [hβ,neg_neg]
    apply original_green_spherical_operator_eq_resolvent Γ l a ha hG
    · intro f
      obtain ⟨hf,hfA⟩ := partialResolvent_right A β hRes f
      refine ⟨hf,?_⟩
      change A ⟨partialResolvent A β f,hf⟩ +
        ((a : ℂ) * ((a : ℂ) - 1)) • partialResolvent A β f = f
      rw [hCoeff,neg_smul,← sub_eq_add_neg]
      exact hfA
    · intro f
      change partialResolvent A β (A f + ((a : ℂ) * ((a : ℂ) - 1)) • (f : ActualPDE.L2Space l.group)) = f
      rw [hCoeff,neg_smul,← sub_eq_add_neg]
      exact partialResolvent_left A β hRes f
  have hGPair := actual_regularized_green_inner_dirichlet Γ l r w hr hw c u v hu hv huK hvK
    (hu.memLp_of_hasCompactSupport huK) (hv.memLp_of_hasCompactSupport hvK) M hM
  change inner ℂ ((hv.memLp_of_hasCompactSupport hvK).toLp v)
    (R ((hu.memLp_of_hasCompactSupport huK).toLp u)) = _
  rw [show R ((hu.memLp_of_hasCompactSupport huK).toLp u) =
    originalGreenSphericalOperator Γ l r hr ((hu.memLp_of_hasCompactSupport huK).toLp u) -
    originalGreenSphericalOperator Γ l w hw ((hu.memLp_of_hasCompactSupport huK).toLp u) from by
      rw [hR r hr,hR w hw]; rfl,hGPair]
  let D := dirichletCell l.group UpperHalfPlane.I
  let π := OrbitSurface.projection l.group
  have hD : MeasurePreserving π (volume.restrict D) ν :=
    ⟨OrbitSurface.measurable_projection l.group,
      (OrbitSurface.area_eq_map_restrict l.group (isFundamentalDomain_dirichletCell _ _)).symm⟩
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hF : Continuous (fun y => K x y * u y) :=
    (hK.comp (continuous_const.prodMk continuous_id)).mul hu
  have hMap : (∫ y, K x y * u y ∂Measure.map π (volume.restrict D)) =
      ∫ y in D, K x (π y) * u (π y) :=
    integral_map hD.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hD.map_eq] at hMap
  change inner ℂ (v x) (∫ y in D, K x (π y) * u (π y)) =
    conj (v x) * (∫ y, K x y * u y ∂ν)
  rw [hMap.symm,RCLike.inner_apply,mul_comm]

end WP.V5.Spectral.SchulzeExact
