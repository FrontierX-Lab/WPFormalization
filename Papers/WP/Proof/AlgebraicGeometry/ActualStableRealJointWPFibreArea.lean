import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreLog

/-! At every ordinary point the log density is read on one analytic upper half-plane branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Set
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise UpperHalfPlane Manifold

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation
namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle
open Function.Periodic
namespace Filling

variable {Γ Δ : Subgroup SL₂} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ
local notation "π₁" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ

variable {f : ℂ → FilledPoint Γ} {z : ℂ} {r s : ℝ}

def branchLog (a : ℂ → ℂ) (z : ℂ) :=
  Real.log (Complex.normSq (deriv a z) / (2 * (a z).im ^ 2))

theorem regular_area (h : Immerses Γ f z) (ho : f z ∈ range (oldPoint Γ)) :
    ∃ a, ∀ᶠ v in 𝓝 z, AnalyticAt ℂ a v ∧ deriv a v ≠ 0 ∧
      PullMetric (areaLog f v) a v ∧ areaLog f v = branchLog a v ∧
      ∃ u : ℍ, ↑u = a v ∧ f v = oldPoint Γ (π₀ u) := by
  obtain ⟨q, hq⟩ := ho
  let b := chartAt ℂ (oldPoint Γ q)
  let a := b ∘ f
  have hm : f z ∈ b.source := by rw [← hq]; exact mem_chart_source _ _
  have hc := coordinate Γ h hm
  have hh := h.1.continuousAt.eventually (b.open_source.mem_nhds hm)
  have hd : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ a w ∧ deriv a w ≠ 0 ∧
      ∃ u : ℍ, ↑u = a w ∧ f w = oldPoint Γ (π₀ u) := by
    filter_upwards [hc.1.eventually_analyticAt, hc.1.deriv.continuousAt.eventually_ne hc.2, hh]
      with w hw hn hs
    exact ⟨hw, hn, old_parameter Γ q _ hs⟩
  refine ⟨a, ?_⟩
  filter_upwards [hd.eventually_nhds] with v hv
  obtain ⟨ha, hn, ho⟩ := hv.self_of_nhds
  have hp : 0 < (a v).im := by
    obtain ⟨u, hu, _⟩ := ho
    rw [← hu]
    exact u.im_pos
  have hm' : PullMetric (branchLog a v) a v := by
    have ht := Complex.normSq_pos.mpr hn
    refine ⟨hp, ha.differentiableAt, ?_⟩
    rw [branchLog, Real.exp_log (by positivity)]
    field_simp
  have hr : ReadsArea f v (branchLog a v) :=
    ⟨a, hm', hv.mono fun _ hw => ⟨hw.1.differentiableAt, hw.2.2⟩⟩
  rw [hr.eq]
  exact ⟨ha, hn, hm', rfl, ho⟩

end Filling
end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
