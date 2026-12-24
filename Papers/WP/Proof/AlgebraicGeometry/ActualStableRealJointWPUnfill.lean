import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPointedUniformizations
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPHalfPlaneRigidity
import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingLift

/-! Restrict filled biholomorphisms to the actual old quotients. -/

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

theorem unfill_analytic (p : OrbitSurface Γ) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (oldInclusionPartial Γ).symm (oldPoint Γ p) := by
  let e := oldFilledChart Γ p
  have ha := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    (chart_mem_maximalAtlas (oldPoint Γ p)) (mem_chart_source ℂ (oldPoint Γ p))
  have hd := old_inverse_to_old_analytic Γ p (chartAt ℂ p p) (mem_chart_target ℂ p)
  have he : e (oldPoint Γ p) = chartAt ℂ p p := oldFilledChart_oldPoint Γ p p
  apply (hd.comp_of_eq ha he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds (oldFilledChart_mem_source Γ p)] with q hq
  exact congrArg (oldInclusionPartial Γ).symm (e.left_inv hq).symm

def restrictOld (e : FilledPoint Γ → FilledPoint Δ) : OrbitSurface Γ → OrbitSurface Δ :=
  (oldInclusionPartial Δ).symm ∘ e ∘ oldPoint Γ

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem restrictOld_eq {e : FilledPoint Γ → FilledPoint Δ}
    (h : ∀ p, e (oldPoint Γ p) ∈ Set.range (oldPoint Δ)) (p : OrbitSurface Γ) :
    oldPoint Δ (restrictOld Γ Δ e p) = e (oldPoint Γ p) := by
  obtain ⟨q, hq⟩ := h p
  simp only [restrictOld, Function.comp_apply, ← hq, oldPartial_symm_oldPoint]

theorem restrictOld_analytic {e : FilledPoint Γ → FilledPoint Δ}
    (he : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω e) (h : ∀ p, e (oldPoint Γ p) ∈ Set.range (oldPoint Δ)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (restrictOld Γ Δ e) := by
  intro p
  obtain ⟨q, hq⟩ := h p
  exact (unfill_analytic Δ q).comp_of_eq ((he.comp (oldPoint_analytic Γ)) p) hq.symm

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
