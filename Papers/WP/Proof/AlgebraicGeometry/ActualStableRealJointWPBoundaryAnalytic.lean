import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryMotion

/-! Removability in the filled charts supplies holomorphicity at the actual cusp centres. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.Geometry.HyperbolicModel IsManifold


variable (Γ Δ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π₀" => OrbitSurface.projection Γ
local notation "π₁" => OrbitSurface.projection Δ

open Metric Set WP.V5.Local.ConformalWitness.FiniteCuspCap

variable (f : FilledPoint Γ → FilledPoint Δ) (β : SL₂)
  (hf : ∀ z : ℍ, f (oldPoint Γ (OrbitSurface.projection Γ z)) = oldPoint Δ
    (OrbitSurface.projection Δ (β • z)))
local notation "end₀" a => newPoint Γ (Quotient.mk (parabolicCuspSetoid Γ) a)
local notation "end₁" b => newPoint Δ (Quotient.mk (parabolicCuspSetoid Δ) b)

include β hf in
theorem analytic_centre (c : ParabolicCuspClass Γ)
    (h : ContinuousAt f (newPoint Γ c)) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f (newPoint Γ c) := by
  let x := newPoint Γ c
  let D := chartAt ℂ x
  let E := chartAt ℂ (f x)
  let F := E ∘ f ∘ D.symm
  have hx : D x = 0 := centre_zero Γ c
  have hD : (0 : ℂ) ∈ D.target := hx ▸ mem_chart_target ℂ x
  have he : D.symm 0 = x := by rw [← hx]; exact D.left_inv (mem_chart_source _ _)
  have hE : f (D.symm 0) ∈ E.source := he.symm ▸ mem_chart_source ℂ (f (D.symm 0))
  have hg : ContinuousAt (f ∘ D.symm) 0 := h.comp_of_eq (D.symm.continuousAt hD) he
  have ht : ContinuousAt F 0 := ContinuousAt.comp (f := f ∘ D.symm)
    (E.continuousAt hE) hg
  have ha : AnalyticAt ℂ F 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ ht
    have hd₀ : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ D.target :=
      nhdsWithin_le_nhds (D.open_target.mem_nhds hD)
    have he₀ : ∀ᶠ w in 𝓝[≠] (0 : ℂ), (f ∘ D.symm) w ∈ E.source :=
      nhdsWithin_le_nhds (hg.eventually (E.open_source.eventually_mem hE))
    filter_upwards [self_mem_nhdsWithin, hd₀, he₀] with z hz hd h'
    have hu := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
      (chart_mem_maximalAtlas x) hd
    have hv := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
      (chart_mem_maximalAtlas (f x)) h'
    have hn : ‖z‖ < fillRadius := by
      change z ∈ (centerFilledChart Γ c).target at hd
      rw [centerFilledChart_target] at hd
      exact hd
    let v : PuncturedDisk fillRadius := ⟨z, hz, hn⟩
    have hw : D.symm z = oldPoint Γ (classDiskMap Γ fillCut fillCut_pos c v) :=
      (centerFilledChart_symm_apply Γ c z hn).trans (centerChart_puncture Γ c v)
    have hf' := (old_analytic Γ Δ f β hf _).comp_of_eq hu hw
    exact (hv.comp (f := f ∘ D.symm) z hf').contDiffAt.analyticAt.differentiableAt
  refine contMDiffAt_iff.mpr ⟨h, ?_⟩
  change ContDiffWithinAt ℂ ω F _ (D x)
  rw [hx]
  exact ha.contDiffAt.contDiffWithinAt

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
