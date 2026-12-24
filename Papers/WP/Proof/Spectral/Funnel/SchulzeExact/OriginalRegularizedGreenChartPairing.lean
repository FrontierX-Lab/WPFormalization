import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRegularizedGreenPairing
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedGreenUniformTails

/-! Compact spatial matrix coefficients use the exact physical product area
under separate original injective projection charts. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane InnerProductSpace ENNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "qArea" => ActualPDE.surfaceArea l.group
local notation "π" => OrbitSurface.projection l.group
local notation "D" => dirichletCell l.group UpperHalfPlane.I

private theorem restrict_integral_of_zero_off {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Set X) (hS : MeasurableSet S) (f : X → ℂ)
    (hf : ∀ x ∉ S, f x = 0) :
    (∫ x, f x ∂μ) = ∫ x in S, f x ∂μ := by
  rw [← integral_indicator hS]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx,hf x hx]

/-- The same measured regularized matrix coefficient can be integrated
on the two chosen fixed physical charts. The projections are allowed to
overlap and each is used with its own true hyperbolic area. -/
theorem actual_regularized_green_inner_compact_charts
    (s w : ℝ) (hs : 1 < s) (hw : 1 < w) (c : ℂ)
    (hKernel : Continuous (Function.uncurry (orbitRegularizedGreenDifferenceKernel l.group
      (Function.update (fun r : ℝ => freeHyperbolicGreenProfile (s : ℂ) r -
        freeHyperbolicGreenProfile (w : ℂ) r) 0 c))))
    (K L : Set ℍ) (hK : IsCompact K) (hL : IsCompact L)
    (hInjK : InjOn π K) (hInjL : InjOn π L)
    (u v : Q → ℂ) (hu : Continuous u) (hv : Continuous v)
    (hcu : HasCompactSupport u) (hcv : HasCompactSupport v)
    (hU : MemLp u 2 qArea) (hV : MemLp v 2 qArea)
    (M : ℝ) (hM : ∀ q, ‖u q‖ ≤ M)
    (u₀ v₀ : ℍ → ℂ) (hu₀ : Continuous u₀) (hv₀ : Continuous v₀)
    (hSuppU : ∀ q ∉ π '' L, u q = 0) (hSuppV : ∀ q ∉ π '' K, v q = 0)
    (hReadU : ∀ x ∈ L, u (π x) = u₀ x) (hReadV : ∀ x ∈ K, v (π x) = v₀ x) :
    let P := Function.update (fun r : ℝ => freeHyperbolicGreenProfile (s : ℂ) r -
      freeHyperbolicGreenProfile (w : ℂ) r) 0 c
    inner ℂ (hV.toLp v) (originalGreenSphericalOperator Γ l s hs (hU.toLp u) -
        originalGreenSphericalOperator Γ l w hw (hU.toLp u)) =
      ∫ p in K ×ˢ L, star (v₀ p.1) *
        ((∑' g : l.group, P (dist p.1 (g • p.2))) * u₀ p.2) ∂(Measure.prod volume volume) := by
  let P := Function.update (fun r : ℝ => freeHyperbolicGreenProfile (s : ℂ) r -
    freeHyperbolicGreenProfile (w : ℂ) r) 0 c
  let k := orbitRegularizedGreenDifferenceKernel l.group P
  let π₀ := OrbitSurface.projection l.group
  have hπ := OrbitSurface.continuous_projection l.group
  have hDK : MeasurePreserving π₀ (volume.restrict D) qArea :=
    ⟨hπ.measurable,(OrbitSurface.area_eq_map_restrict l.group
      (isFundamentalDomain_dirichletCell l.group UpperHalfPlane.I)).symm⟩
  have hPK := OrbitSurface.measurePreserving_projection_area_restrict l.group hK.measurableSet hInjK
  have hPL := OrbitSurface.measurePreserving_projection_area_restrict l.group hL.measurableSet hInjL
  have hImageK : MeasurableSet (π₀ '' K) := (hK.image hπ).measurableSet
  have hImageL : MeasurableSet (π₀ '' L) := (hL.image hπ).measurableSet
  have hRow (q : Q) :
      (∫ y in D, k q (π₀ y) * u (π₀ y)) = ∫ y in L, k q (π₀ y) * u₀ y := by
    let f (p : Q) := k q p * u p
    have hf : Continuous f := (hKernel.comp (continuous_const.prodMk continuous_id)).mul hu
    calc
      _ = ∫ p, f p ∂qArea := by
        rw [← hDK.map_eq]
        exact (integral_map hDK.measurable.aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ p in π₀ '' L, f p ∂qArea :=
        restrict_integral_of_zero_off qArea _ hImageL f (fun p hp => by
          simp [f,hSuppU p hp])
      _ = ∫ y in L, f (π₀ y) := by
        rw [← hPL.map_eq]
        exact integral_map hPL.measurable.aemeasurable hf.aestronglyMeasurable
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hL.measurableSet] with y hy
        rw [show f (π₀ y) = k q (π₀ y) * u (π₀ y) from rfl,hReadU y hy]
  let F (q : Q) := inner ℂ (v q) (∫ y in L, k q (π₀ y) * u₀ y)
  have hCont : Continuous (fun qp : Q × ℍ => k qp.1 (π₀ qp.2) * u₀ qp.2) :=
    (hKernel.comp (continuous_fst.prodMk (hπ.comp continuous_snd))).mul (hu₀.comp continuous_snd)
  have hF : Continuous F := hv.inner (continuous_parametric_integral_of_continuous hCont hL)
  let X (p : ℍ × ℍ) := star (v₀ p.1) * (k (π₀ p.1) (π₀ p.2) * u₀ p.2)
  have hX : Continuous X :=
    (Complex.continuous_conj.comp (hv₀.comp continuous_fst)).mul
      ((hKernel.comp ((hπ.comp continuous_fst).prodMk (hπ.comp continuous_snd))).mul
        (hu₀.comp continuous_snd))
  change _ = ∫ p in K ×ˢ L, star (v₀ p.1) *
      ((∑' g : l.group, P (dist p.1 (g • p.2))) * u₀ p.2) ∂(Measure.prod volume volume)
  rw [actual_regularized_green_inner_dirichlet Γ l s w hs hw c u v hu hv hcu hcv hU hV M hM]
  change (∫ q, inner ℂ (v q) (∫ y in D, k q (π₀ y) * u (π₀ y)) ∂qArea) = _
  simp_rw [hRow]
  change (∫ q, F q ∂qArea) = _
  calc
    _ = ∫ q in π₀ '' K, F q ∂qArea :=
      restrict_integral_of_zero_off qArea _ hImageK F (fun q hq => by simp [F,hSuppV q hq])
    _ = ∫ x in K, F (π₀ x) := by
      rw [← hPK.map_eq]
      exact integral_map hPK.measurable.aemeasurable hF.aestronglyMeasurable
    _ = ∫ x in K, ∫ y in L, X (x,y) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hInner : IntegrableOn (fun y => k (π₀ x) (π₀ y) * u₀ y) L volume :=
        (hCont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hL
      change inner ℂ (v (π₀ x)) (∫ y in L, k (π₀ x) (π₀ y) * u₀ y) = _
      rw [hReadV x hx]
      calc
        _ = ∫ y in L, inner ℂ (v₀ x) (k (π₀ x) (π₀ y) * u₀ y) :=
          ((innerSL ℂ (v₀ x)).integral_comp_comm hInner).symm
        _ = _ := by
          apply integral_congr_ae
          apply ae_of_all
          intro y
          change inner ℂ (v₀ x) (k (π₀ x) (π₀ y) * u₀ y) =
            star (v₀ x) * (k (π₀ x) (π₀ y) * u₀ y)
          rw [RCLike.inner_apply]
          exact mul_comm _ _
    _ = ∫ p in K ×ˢ L, X p ∂(Measure.prod volume volume) := by
      have hXI : IntegrableOn X (K ×ˢ L) (Measure.prod volume volume) :=
        hX.continuousOn.integrableOn_compact (hK.prod hL)
      rw [IntegrableOn,← Measure.prod_restrict] at hXI
      rw [← Measure.prod_restrict]
      exact (integral_prod X hXI).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun p => by
        dsimp only [X,k,π₀]
        rw [orbit_regularized_green_difference_projection])

end WP.V5.Spectral.SchulzeExact
