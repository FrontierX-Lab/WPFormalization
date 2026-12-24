import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledUniformization

/-! A conformal germ stays conformal after an invertible holomorphic coordinate change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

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
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift

variable {G : SurfaceGroup} {f g : ℂ → CompleteSurface G} {z : ℂ}

theorem Conformal.transfer (δ : OpenPartialHomeomorph ℂ ℂ) (hz : z ∈ δ.source)
    (hd : AnalyticAt ℂ δ z) (hi : AnalyticAt ℂ δ.symm (δ z))
    (hf : Conformal G f (δ z)) (he : g =ᶠ[𝓝 z] f ∘ δ) : Conformal G g z := by
  obtain ⟨ha, k, hk, hp⟩ := hf
  have hg : g z = f (δ z) := he.self_of_nhds
  refine ⟨(ha.comp z hd.contDiffAt.contMDiffAt).congr_of_eventuallyEq he, δ.symm ∘ k, ?_, ?_⟩
  · rw [hg]
    have ht : k (f (δ z)) = δ z := hp.self_of_nhds
    exact hi.contDiffAt.contMDiffAt.comp_of_eq hk ht
  · filter_upwards [he, hd.continuousAt.eventually hp, δ.open_source.mem_nhds hz] with w hw hw' ht
    have hs : k (f (δ w)) = δ w := hw'
    change δ.symm (k (g w)) = w
    rw [hw, Function.comp_apply, hs, δ.left_inv ht]

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
