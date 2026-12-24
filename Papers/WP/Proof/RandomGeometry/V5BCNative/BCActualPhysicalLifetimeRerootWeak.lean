import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalLifetimeRecodeContinuous
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalLifetimeIndependentReroot
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Independent phases can be taken through the complete lifetime
weak limit using ordinary continuous maps on the actual real-time paths. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.TangentCoding

private def unitNonnegativeBridge (e : C(ℝ, ℝ)) : C(I, ℝ) :=
  ⟨fun t => max 0 (e t - ((1 - (t : ℝ)) * e 0 + (t : ℝ) * e 1)), by fun_prop⟩

private theorem continuous_unitNonnegativeBridge : Continuous unitNonnegativeBridge := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(ℝ, ℝ) × I =>
    max 0 (z.1 z.2 - ((1 - (z.2 : ℝ)) * z.1 0 + (z.2 : ℝ) * z.1 1)))
  fun_prop

private def contourBridgeExtension (e : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  extendDurationPath zero_le_one (unitNonnegativeBridge e)

private theorem contourBridgeExtension_rooted (e : C(ℝ, ℝ)) :
    contourBridgeExtension e ∈ rootedUnitContourLifetimes := by
  have hRead (t : I) : contourBridgeExtension e t = unitNonnegativeBridge e t := by
    change unitNonnegativeBridge e (projIcc 0 1 zero_le_one t.val) = _
    rw [projIcc_of_mem zero_le_one t.property]
  have h0 : contourBridgeExtension e 0 = 0 := by
    have h := hRead 0
    norm_num [unitNonnegativeBridge] at h
    exact h
  have h1 : contourBridgeExtension e 1 = 0 := by
    have h := hRead 1
    norm_num [unitNonnegativeBridge] at h
    exact h
  refine ⟨h0,h1,fun t ht => ?_⟩
  have h := hRead ⟨t,ht⟩
  exact h ▸ le_max_left _ _

private theorem contourBridgeExtension_eqOn (e : C(ℝ, ℝ)) (h : e ∈ rootedUnitContourLifetimes) :
    EqOn (contourBridgeExtension e) e (Icc (0 : ℝ) 1) := by
  intro t ht
  change unitNonnegativeBridge e (projIcc 0 1 zero_le_one t) = e t
  rw [projIcc_of_mem zero_le_one ht]
  change max 0 (e t - ((1-t) * e 0 + t * e 1)) = e t
  rw [h.1,h.2.1,mul_zero,mul_zero,add_zero,sub_zero,max_eq_right (h.2.2 t ht)]

private def continuousPhysicalReroot (z : I × C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  recodeUnitContourLifetime z.1 (contourBridgeExtension z.2)

private theorem continuous_continuousPhysicalReroot : Continuous continuousPhysicalReroot := by
  have h : Continuous contourBridgeExtension :=
    continuous_extendPhysicalUnitContour.comp continuous_unitNonnegativeBridge
  exact continuous_recodeUnitContourLifetime_rooted.comp (continuous_fst.prodMk
    ((h.comp continuous_snd).subtype_mk (fun z => contourBridgeExtension_rooted z.2)))

private theorem continuousPhysicalReroot_eq (r : I) (e : C(ℝ, ℝ))
    (he : e ∈ rootedUnitContourLifetimes) :
    continuousPhysicalReroot (r,e) = recodeUnitContourLifetime r e := by
  ext t
  let x := projIcc 0 1 zero_le_one t
  let u := finiteContourRotate r x
  let E := contourBridgeExtension e
  have hE := contourBridgeExtension_rooted e
  have hEq := contourBridgeExtension_eqOn e he
  change recodeUnitContourLifetime r E t = recodeUnitContourLifetime r e t
  rw [recodeUnitContourLifetime, dite_eq_left hE, recodeUnitContourLifetime, dite_eq_left he]
  change rotatedUnitContourLabels r (intervalLabelCost E r) x =
    rotatedUnitContourLabels r (intervalLabelCost e r) x
  rw [rotatedUnitContourLabels_apply,rotatedUnitContourLabels_apply]
  change intervalLabelCost E r u = intervalLabelCost e r u
  change E r + E u - 2 * sInf ((E : ℝ → ℝ) '' uIcc (r : ℝ) (u : ℝ)) =
    e r + e u - 2 * sInf ((e : ℝ → ℝ) '' uIcc (r : ℝ) (u : ℝ))
  have hSub : uIcc (r : ℝ) (u : ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    rw [uIcc] at hy
    exact ⟨(le_min r.property.1 u.property.1).trans hy.1,
      hy.2.trans (max_le r.property.2 u.property.2)⟩
  rw [hEq r.property,hEq u.property, (hEq.mono hSub).image_eq]

private theorem physicalReroot_map_eq (μ : ProbabilityMeasure I)
    (ν : ProbabilityMeasure C(ℝ, ℝ))
    (h : ∀ᵐ e ∂ν.toMeasure, e ∈ rootedUnitContourLifetimes) :
    (μ.prod ν).toMeasure.map continuousPhysicalReroot =
      (μ.prod ν).toMeasure.map (fun z : I × C(ℝ, ℝ) => recodeUnitContourLifetime z.1 z.2) := by
  apply Measure.map_congr
  change _ =ᵐ[μ.toMeasure.prod ν.toMeasure] _
  have hLift := (Measure.quasiMeasurePreserving_snd (μ := μ.toMeasure) (ν := ν.toMeasure)).ae h
  filter_upwards [hLift] with z hz
  exact continuousPhysicalReroot_eq z.1 z.2 hz

/-- At an independent phase, convergence of the entire real-time
rooted lifetime to the published radial law is preserved under rerooting. -/
theorem normalizedExcursionRadialBridgeLaw_independent_recode_weak
    (μ : ProbabilityMeasure I) (ν : ℕ → ProbabilityMeasure C(ℝ, ℝ))
    (h : ∀ n, ∀ᵐ e ∂(ν n).toMeasure, e ∈ rootedUnitContourLifetimes)
    (hWeak : Tendsto ν atTop (𝓝 normalizedExcursionRadialBridgeLaw)) :
    Tendsto (fun n => (μ.prod (ν n)).map
      (fun z : I × C(ℝ, ℝ) => recodeUnitContourLifetime z.1 z.2))
      atTop (𝓝 normalizedExcursionRadialBridgeLaw) := by
  let p := normalizedExcursionRadialBridgeLaw
  let R (z : I × C(ℝ, ℝ)) := recodeUnitContourLifetime z.1 z.2
  have hp : ∀ᵐ e ∂p.toMeasure, e ∈ rootedUnitContourLifetimes := by
    filter_upwards [ae_endpoints_normalizedExcursionRadialBridgeLaw,
      ae_holder_normalizedExcursionRadialBridgeLaw] with e hEnd hNon
    exact ⟨hEnd.1,hEnd.2,hNon.1⟩
  have hContinuous : Continuous (fun z : ProbabilityMeasure I × ProbabilityMeasure C(ℝ, ℝ) =>
      z.1.prod z.2) := ProbabilityMeasure.continuous_prod
  have hμ : Tendsto (fun _ : ℕ => μ) atTop (𝓝 μ) := tendsto_const_nhds
  have hProd : Tendsto (fun n => μ.prod (ν n)) atTop (𝓝 (μ.prod p)) :=
    hContinuous.continuousAt.tendsto.comp (hμ.prodMk_nhds hWeak)
  have hConv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hProd
    continuous_continuousPhysicalReroot
  have hTerm (n : ℕ) : (μ.prod (ν n)).map continuousPhysicalReroot = (μ.prod (ν n)).map R :=
    Subtype.ext (physicalReroot_map_eq μ (ν n) (h n))
  have hLim : (μ.prod p).map continuousPhysicalReroot = p := by
    apply Subtype.ext
    change (μ.prod p).toMeasure.map continuousPhysicalReroot = p.toMeasure
    rw [physicalReroot_map_eq μ p hp]
    exact normalizedExcursionRadialBridgeLaw_independent_recode μ
  change Tendsto (fun n => (μ.prod (ν n)).map R) atTop (𝓝 p)
  simp only [hTerm,hLim] at hConv
  exact hConv

end WP.V5.Brownian.MeasuredReroot
