import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalAtlasBall
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.AnalyticAtlas

/-! The exact tangent-strength condition of the filled ball transport may
be proved in any actual old or stock chart containing the point. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle

section ArbitraryArea
variable (G K : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology K] [IsCancelSMul K ℍ]

private theorem group_chart_transition_real_tangent
    (p q : FilledPoint G) (u : ℂ)
    (hu : u ∈ ((chartAt ℂ p).symm.trans (chartAt ℂ q)).source) :
    let A := (chartAt ℂ p).symm.trans (chartAt ℂ q)
    DifferentiableAt ℝ (A : ℂ → ℂ) u ∧ ∀ v : ℂ,
      Real.sqrt (groupPointCoefficient G q (A u)) * ‖fderiv ℝ (A : ℂ → ℂ) u v‖ =
        Real.sqrt (groupPointCoefficient G p u) * ‖v‖ := by
  intro A
  have hA₁ := (filled_transition G (chartAt ℂ p) (chartAt ℂ q)
    (chart_mem_atlas ℂ p) (chart_mem_atlas ℂ q)).contDiffAt
      (A.open_source.mem_nhds hu)
  have hDiff : DifferentiableAt ℂ (A : ℂ → ℂ) u := hA₁.differentiableAt (by norm_num)
  have hD := hDiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  refine ⟨hD.differentiableAt,fun v => ?_⟩
  have hPu := groupPointCoefficient_positive G p u hu.1
  have hQu := groupPointCoefficient_positive G q (A u) ((chartAt ℂ q).map_source hu.2)
  have hRoot : Real.sqrt (groupPointCoefficient G q (A u)) * ‖deriv (A : ℂ → ℂ) u‖ =
      Real.sqrt (groupPointCoefficient G p u) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hQu.le,Real.sq_sqrt hPu.le]
    exact (groupPointCoefficient_transition G p q u hu).symm
  rw [hD.fderiv]
  change _ * ‖v * deriv (A : ℂ → ℂ) u‖ = _
  rw [mul_comm v,norm_mul,← mul_assoc,hRoot]

/-- Tensor equality in arbitrary selected original charts implies the
preferred-chart real tangent identity used by the exact ball theorem. -/
theorem group_filled_chart_tangent_of_selected_charts
    (e : OpenPartialHomeomorph (FilledPoint G) (FilledPoint K))
    (x p : FilledPoint G) (q : FilledPoint K)
    (hx : x ∈ e.source) (hp : x ∈ (chartAt ℂ p).source) (hq : e x ∈ (chartAt ℂ q).source)
    (hLocal : DifferentiableAt ℝ ((chartAt ℂ q) ∘ e ∘ (chartAt ℂ p).symm) (chartAt ℂ p x))
    (hTensor : ∀ v : ℂ,
      Real.sqrt (groupPointCoefficient K q (chartAt ℂ q (e x))) *
        ‖fderiv ℝ ((chartAt ℂ q) ∘ e ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) v‖ =
      Real.sqrt (groupPointCoefficient G p (chartAt ℂ p x)) * ‖v‖) :
    DifferentiableAt ℝ (groupFilledLocalCoordinateMap G K e x) (chartAt ℂ x x) ∧
      ∀ v : ℂ,
        Real.sqrt (groupPointCoefficient K (e x) (chartAt ℂ (e x) (e x))) *
          ‖fderiv ℝ (groupFilledLocalCoordinateMap G K e x) (chartAt ℂ x x) v‖ =
        Real.sqrt (groupPointCoefficient G x (chartAt ℂ x x)) * ‖v‖ := by
  let c₀ := chartAt ℂ x
  let c₁ := chartAt ℂ p
  let d₀ := chartAt ℂ (e x)
  let d₁ := chartAt ℂ q
  let A := c₀.symm.trans c₁
  let B := d₁.symm.trans d₀
  let H := d₁ ∘ e ∘ c₁.symm
  let u := c₀ x
  let v := c₁ x
  let w := d₁ (e x)
  have hX : x ∈ c₀.source := mem_chart_source ℂ x
  have hY : e x ∈ d₀.source := mem_chart_source ℂ (e x)
  have hU : u ∈ A.source := ⟨c₀.map_source hX, by
    change c₀.symm (c₀ x) ∈ c₁.source
    rwa [c₀.left_inv hX]⟩
  have hW : w ∈ B.source := ⟨d₁.map_source hq, by
    change d₁.symm (d₁ (e x)) ∈ d₀.source
    rwa [d₁.left_inv hq]⟩
  have hA : A u = v := by
    change c₁ (c₀.symm (c₀ x)) = c₁ x
    rw [c₀.left_inv hX]
  have hH : H v = w := by
    change d₁ (e (c₁.symm (c₁ x))) = d₁ (e x)
    rw [c₁.left_inv hp]
  have hB : B w = d₀ (e x) := by
    change d₀ (d₁.symm (d₁ (e x))) = d₀ (e x)
    rw [d₁.left_inv hq]
  obtain ⟨hDiffA,hTenA⟩ := group_chart_transition_real_tangent G x p u hU
  obtain ⟨hDiffB,hTenB⟩ := group_chart_transition_real_tangent K q (e x) w hW
  change DifferentiableAt ℝ H v at hLocal
  have heCont : ContinuousAt (e : FilledPoint G → FilledPoint K) x :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hx)
  have hcCont : ContinuousAt c₀.symm u :=
    c₀.continuousOn_symm.continuousAt (c₀.open_target.mem_nhds hU.1)
  have hCont : ContinuousAt ((e : FilledPoint G → FilledPoint K) ∘ c₀.symm) u :=
    (show ContinuousAt (e : FilledPoint G → FilledPoint K) (c₀.symm u) by
      change ContinuousAt _ (c₀.symm (c₀ x))
      rwa [c₀.left_inv hX]).comp hcCont
  have hNear : ∀ᶠ z in 𝓝 u, e (c₀.symm z) ∈ d₁.source := by
    apply hCont.eventually
    change d₁.source ∈ 𝓝 (e (c₀.symm (c₀ x)))
    rw [c₀.left_inv hX]
    exact d₁.open_source.mem_nhds hq
  have hComp : groupFilledLocalCoordinateMap G K e x =ᶠ[𝓝 u] (B : ℂ → ℂ) ∘ H ∘ (A : ℂ → ℂ) := by
    filter_upwards [A.open_source.mem_nhds hU,hNear] with z hz hnear
    change d₀ (e (c₀.symm z)) = d₀ (d₁.symm (d₁ (e (c₁.symm (c₁ (c₀.symm z))))))
    have hC : c₀.symm z ∈ c₁.source := hz.2
    rw [c₁.left_inv hC,d₁.left_inv hnear]
  have hDA := hDiffA.hasFDerivAt
  have hDH : HasFDerivAt H (fderiv ℝ H v) (A u) := hA ▸ hLocal.hasFDerivAt
  have hDB : HasFDerivAt (B : ℂ → ℂ) (fderiv ℝ (B : ℂ → ℂ) w) (H (A u)) := by
    rw [hA,hH]
    exact hDiffB.hasFDerivAt
  have hDer := (hDB.comp u (hDH.comp u hDA)).congr_of_eventuallyEq hComp
  refine ⟨hDer.differentiableAt,fun t => ?_⟩
  change _ * ‖fderiv ℝ (groupFilledLocalCoordinateMap G K e x) u t‖ = _
  rw [hDer.fderiv]
  change Real.sqrt (groupPointCoefficient K (e x) (d₀ (e x))) *
      ‖fderiv ℝ (B : ℂ → ℂ) w (fderiv ℝ H v (fderiv ℝ (A : ℂ → ℂ) u t))‖ = _
  rw [← hB,hTenB,hTensor]
  change Real.sqrt (groupPointCoefficient G p v) * ‖fderiv ℝ (A : ℂ → ℂ) u t‖ = _
  rw [← hA]
  exact hTenA t

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance changeFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance changeFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance changeSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance changeSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- Tensor equality in arbitrary selected original charts implies the
preferred-chart real tangent identity used by the exact ball theorem. -/
theorem filled_chart_tangent_of_selected_charts
    (e : OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group))
    (x p : FilledPoint C.lift.group) (q : FilledPoint D.lift.group)
    (hx : x ∈ e.source) (hp : x ∈ (chartAt ℂ p).source) (hq : e x ∈ (chartAt ℂ q).source)
    (hLocal : DifferentiableAt ℝ ((chartAt ℂ q) ∘ e ∘ (chartAt ℂ p).symm) (chartAt ℂ p x))
    (hTensor : ∀ v : ℂ,
      Real.sqrt (pointCoefficient D q (chartAt ℂ q (e x))) *
        ‖fderiv ℝ ((chartAt ℂ q) ∘ e ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) v‖ =
      Real.sqrt (pointCoefficient C p (chartAt ℂ p x)) * ‖v‖) :
    DifferentiableAt ℝ (filledLocalCoordinateMap C D e x) (chartAt ℂ x x) ∧
      ∀ v : ℂ,
        Real.sqrt (pointCoefficient D (e x) (chartAt ℂ (e x) (e x))) *
          ‖fderiv ℝ (filledLocalCoordinateMap C D e x) (chartAt ℂ x x) v‖ =
        Real.sqrt (pointCoefficient C x (chartAt ℂ x x)) * ‖v‖ := by
  have hT : ∀ v : ℂ,
      Real.sqrt (groupPointCoefficient D.lift.group q (chartAt ℂ q (e x))) *
        ‖fderiv ℝ ((chartAt ℂ q) ∘ e ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) v‖ =
      Real.sqrt (groupPointCoefficient C.lift.group p (chartAt ℂ p x)) * ‖v‖ := by
    simpa only [groupPointCoefficient_eq_pointCoefficient] using hTensor
  simpa only [groupPointCoefficient_eq_pointCoefficient,filledLocalCoordinateMap] using
    group_filled_chart_tangent_of_selected_charts C.lift.group D.lift.group e x p q hx hp hq hLocal hT

end WP.V5.Spectral.ActualFilledNormal
