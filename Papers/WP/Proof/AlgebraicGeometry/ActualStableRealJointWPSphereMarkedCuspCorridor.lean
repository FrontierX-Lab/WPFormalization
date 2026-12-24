import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralRange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingProjected
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedDeck

/-! A connected path over an embedded cusp stays in one horoball. -/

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


open Set Metric Developing
namespace CuspLoop


theorem stay (b : primitiveParabolics Δ) {r : ℝ} (hr : r ≤ 1 / 4) (u : ℝ → ℍ)
    (hu : Continuous u) (hp : ∀ t, π₁ (u t) ∈ cuspRegion Δ r b.val)
    (h₀ : u 0 ∈ displacementRegion b.val r) (s : ℝ) :
    u s ∈ displacementRegion b.val r := by
  let D := displacementRegion b.val r
  have hd : IsOpen D := isOpen_displacementRegion _ _
  have ht : IsClopen (u ⁻¹' D) := by
    refine ⟨isOpen_compl_iff.mp ?_,hd.preimage hu⟩
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨z,hz,hz'⟩ := hp t
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Δ z (u t)).mp hz'
    let v := fun w => (a.val)⁻¹ • u w
    have hv : v t ∈ D := by
      unfold v
      rw [← ha]
      change (a.val)⁻¹ • (a.val • z) ∈ D
      rwa [inv_smul_smul]
    have hv' : Continuous v := (isometry_smul ℍ _).continuous.comp hu
    filter_upwards [hv'.continuousAt.eventually (hd.eventually_mem hv)] with w hw hw'
    have hw'' : a.val • v w ∈ D := by unfold v; rw [smul_inv_smul]; exact hw'
    obtain ⟨n,hn⟩ := parabolic_identification_is_power Δ b.val b.property.1
      b.property.2.1 b.property.2.2 r hr a _ hw hw''
    apply ht
    change u t ∈ D
    rw [← ha,hn]
    change ((b.val : SL₂) ^ n) • z ∈ D
    exact (zpow_mem_displacementRegion _ _ _ _).mpr hz
  exact show s ∈ u ⁻¹' D from (ht.eq_univ ⟨0,h₀⟩).symm ▸ mem_univ _

end CuspLoop
end Filling
end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
