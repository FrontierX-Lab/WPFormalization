import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceEquation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceJetOrder
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskIsolatedWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkedOrders

/-! Read the actual uniformizing metric in canonical algebraic coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
namespace Surface
namespace Genus
open Vertical Deligne.Sections Deligne.Graph

open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Liouville Physical.Liouville.Puncture Physical.Boundary
open WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.Representation
open Pieces.Moving Pieces.Moving.FibreIntegral MeasureTheory Set InnerProductSpace Laplacian
open scoped Real

variable {g n m : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily K₀ g n} [Smooth C.prestable.projection]
    {R : CofiniteSurfaceGroup} {P : FN.PeripheralSystem R.val m}
    (ρ : MarkedRepresentation P 0)
    (K : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage ρ))
    (D : Disk C.prestable.projection) {z : ℂ}
attribute [local instance] Deligne.Adjunction.separated
local notation "M" => Deligne.Adjunction.atlas C
local notation "W" q:max => ActualRelativeCanonicalModuleFrame.originalOpen (M q)
local notation "φ" D:max => areaLog (K ∘ parametrization hr D)

def cuspPoint (i : Fin m) : Point C.prestable.curve := (K.symm (markedCentre ρ i)).point

theorem cuspPoint_injective : Function.Injective (cuspPoint ρ K) :=
  fun _ _ h => (centre_injective ρ) (K.symm.injective (Surface.ext h))

theorem old_iff (hz : z ∈ ball 0 D.r) :
    Ordinary (markedImage ρ) (K (parametrization hr D z)) ↔
      ∀ i, D.point z ≠ cuspPoint ρ K i := by
  rw [ordinary_iff ρ]
  refine forall_congr' fun i => not_congr ⟨fun h => ?_, fun h => ?_⟩
  · rw [← param_point hr D hz]
    exact congrArg Surface.point (K.eq_symm_apply.mpr h)
  exact K.eq_symm_apply.mp (Surface.ext ((param_point hr D hz).trans h))

theorem density_regular (hz : z ∈ ball 0 D.r) (h : ∀ i, D.point z ≠ cuspPoint ρ K i) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (φ D) y ∧ Δ (φ D) y = 4 * Real.exp ((φ D) y) := by
  obtain ⟨b, hb⟩ := regular_area (uniformized_disk hr K D hz) ((old_iff ρ K D hz).mpr h)
  filter_upwards [hb.eventually_nhds] with y hy
  exact liouville (b := b) (hy.mono fun _ hy' =>
    ⟨hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2.1⟩)

theorem density_cusp (hz : z ∈ ball 0 D.r) {i : Fin m} (h : D.point z = cuspPoint ρ K i) :
    CompleteCusp (φ D) z :=
  cusp_area (uniformized_disk hr K D hz) (fun h' => ((old_iff ρ K D hz).mp h') i h)

end Genus
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
