import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicModelGreen
import Mathlib.MeasureTheory.Integral.Prod

/-! Real original cyclic resolvent pairings read the literal measured
period cell used by the separated physical cutoff kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped UpperHalfPlane MatrixGroups InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.ActualOperator
open WP.V5.Task2.CriticalMoving.PartialSpectral

private theorem measurable_actual_quotient_green_pair (G : Subgroup SL(2, ℝ))
    [DiscreteTopology G] [IsCancelSMul G ℍ] (r : ℝ) (hr : 1 < r) :
    Measurable (fun p : OrbitSurface G × OrbitSurface G => orbitHyperbolicGreenKernel G (r : ℂ) p.1 p.2) := by
  let D := OrbitSurface.fundamentalDomain G
  let q := OrbitSurface.projection G
  let E (x : D) := q x.val
  have hD := OrbitSurface.measurable_fundamentalDomain G
  have hI : Function.Injective E := fun x y h =>
    Subtype.ext (OrbitSurface.injOn_fundamentalDomain G x.property y.property h)
  have hS : Function.Surjective E := by
    intro x
    obtain ⟨z,hz,rfl⟩ : x ∈ q '' D := by rw [OrbitSurface.image_fundamentalDomain G]; trivial
    exact ⟨⟨z,hz⟩,rfl⟩
  have hM : Measurable E := (OrbitSurface.measurable_projection G).comp measurable_subtype_coe
  have hB : MeasurableEmbedding E := by
    refine ⟨hI,hM,?_⟩
    intro U hU
    have hv := (MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hU
    have hInj : InjOn q ((Subtype.val : D → ℍ) '' U) :=
      (OrbitSurface.injOn_fundamentalDomain G).mono (Subtype.coe_image_subset D U)
    change MeasurableSet ((q ∘ (Subtype.val : D → ℍ)) '' U)
    rw [image_comp]
    exact hv.image_of_continuousOn_injOn (OrbitSurface.continuous_projection G).continuousOn hInj
  let e := Equiv.ofBijective E ⟨hI,hS⟩
  have hInv : Measurable e.symm := hB.measurable_comp_iff.mp (by
    have he : E ∘ e.symm = id := funext e.apply_symm_apply
    rw [he]
    exact measurable_id)
  let L (x : OrbitSurface G) : ℍ := (e.symm x).val
  have hL : Measurable L := measurable_subtype_coe.comp hInv
  have hQ (x : OrbitSurface G) : q (L x) = x := e.apply_symm_apply x
  have hEq (p : OrbitSurface G × OrbitSurface G) :
      orbitHyperbolicGreenKernel G (r : ℂ) p.1 p.2 =
        periodizedHyperbolicGreenKernel G (r : ℂ) (L p.1) (L p.2) := by
    rw [← orbit_hyperbolic_green_projection]
    change orbitHyperbolicGreenKernel G (r : ℂ) p.1 p.2 =
      orbitHyperbolicGreenKernel G (r : ℂ) (q (L p.1)) (q (L p.2))
    rw [hQ,hQ]
  simp_rw [hEq]
  unfold periodizedHyperbolicGreenKernel
  apply Measurable.tsum
  intro g
  apply (free_hyperbolic_green_profile_measurable r hr).comp
  exact (hL.comp measurable_fst).dist ((continuous_const_smul g).measurable.comp (hL.comp measurable_snd))

/-- The actual negative model inverse has its literal Green kernel on
any measured period coordinate, for all original compact smooth tests. -/
theorem actual_cyclic_model_resolvent_inner_measured_period
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (H : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (g : SL(2, ℝ)) (hH : H = Subgroup.zpowers g)
    (q : X → OrbitSurface H) (hq : MeasurePreserving q μ (OrbitSurface.area H))
    (hG : GraphSingleValued (closedDifferentialGraph H)) (r : ℝ) (hr : 1 < r)
    (u v : ActualPDE.Surface H → ℂ) (hu : Continuous u) (hv : Continuous v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (hU : MemLp u 2 (ActualPDE.surfaceArea H)) (hV : MemLp v 2 (ActualPDE.surfaceArea H))
    (M : ℝ) (hM : ∀ x, ‖u x‖ ≤ M) :
    inner ℂ (hV.toLp v) (partialResolvent (laplacian H hG) ((r : ℂ)*(1-(r : ℂ))) (hU.toLp u)) =
      ∫ x, inner ℂ (v (q x)) (∫ y, orbitHyperbolicGreenKernel H (r : ℂ) (q x) (q y) * u (q y) ∂μ) ∂μ := by
  let Q := OrbitSurface H
  let ν := OrbitSurface.area H
  let D := dirichletCell H UpperHalfPlane.I
  let π := OrbitSurface.projection H
  let F (p : Q × Q) := orbitHyperbolicGreenKernel H (r : ℂ) p.1 p.2 * u p.2
  let f (x : Q) := ∫ y, F (x,y) ∂ν
  let J (x : Q) := inner ℂ (v x) (f x)
  have hA : ν = Measure.map π (volume.restrict D) :=
    OrbitSurface.area_eq_map_restrict H (isFundamentalDomain_dirichletCell H UpperHalfPlane.I)
  letI : SFinite ν := by rw [hA]; infer_instance
  have hMeas : Measurable F := (measurable_actual_quotient_green_pair H r hr).mul
    (hu.measurable.comp measurable_snd)
  have hF (x : Q) : StronglyMeasurable (fun y => F (x,y)) :=
    (hMeas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  have hDir (x : Q) : f x = ∫ y in D, F (x,π y) := by
    change (∫ y, F (x,y) ∂ν) = _
    rw [hA]
    exact integral_map (OrbitSurface.measurable_projection H).aemeasurable (hF x).aestronglyMeasurable
  have hqMap : Measure.map q μ = ν := hq.map_eq
  have hRow (x : Q) : f x = ∫ y, F (x,q y) ∂μ := by
    change (∫ y, F (x,y) ∂ν) = _
    rw [← hqMap]
    exact integral_map hq.measurable.aemeasurable (hF x).aestronglyMeasurable
  have hf : StronglyMeasurable f := hMeas.stronglyMeasurable.integral_prod_right'
  have hInner : Continuous (fun p : ℂ × ℂ => inner ℂ p.1 p.2) := continuous_inner
  have hJ : StronglyMeasurable J := (hInner.measurable.comp (hv.measurable.prodMk hf.measurable)).stronglyMeasurable
  have hJMap : (∫ x, J x ∂ν) = ∫ x, J (q x) ∂μ := by
    rw [← hqMap]
    exact integral_map hq.measurable.aemeasurable hJ.aestronglyMeasurable
  rw [actual_cyclic_model_resolvent_inner_dirichlet H g hH hG r hr u v hu hv hcu hcv hU hV M hM]
  calc
    _ = ∫ x, J x ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (inner ℂ (v x)) (hDir x).symm
    _ = ∫ x, J (q x) ∂μ := hJMap
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (inner ℂ (v (q x))) (hRow (q x))

end WP.V5.Spectral.SchulzeExact
