import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereDiskMove

/-! A disk center in the stationary region, shared by every sample of the marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1
variable {n : ℕ} (hr : 2 < 2 * 0 + n) {R : CofiniteSurfaceGroup}
  (P : PeripheralSystem R.val n)
  (C : StableMarkedCurveFamily G₀ 0 n) [Smooth C.prestable.projection]
  (E : CompleteSurface R.val ≃ₜ Surface hr C) (F : ℍ ≃ₜ ℍ) (S : SL(2, ℝ))

open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.BorderedWP

theorem centered (hE : ∀ j, E (referenceCentre P j) = marked hr j)
    {φ : ℂ → ℂ} (hφ : φ =ᶠ[𝓝 0] 0) :
    ∃ b : ℍ, φ =ᶠ[𝓝 (read hr C false (E (referenceProjection R (F.symm b))))] 0 := by
  let j := three hr 0
  let f := read hr C false ∘ E
  have hv : E (referenceCentre P j) = loc hr C false 0 := (hE j).trans (loc_zero hr C).symm
  have hy : ContinuousAt f (referenceCentre P j) := by
    apply ContinuousAt.comp _ E.continuous.continuousAt
    rw [hv]
    exact (read_analytic hr C false 0).continuousAt
  have hh : f (referenceCentre P j) = 0 := by
    simp only [f, Function.comp_apply, hv, read_loc]
  have hn : ∀ᶠ v in 𝓝 (referenceCentre P j), φ =ᶠ[𝓝 (f v)] 0 :=
    hy.eventually (by rw [hh]; exact hφ.eventually_nhds)
  let U := {v | φ =ᶠ[𝓝 (f v)] 0}
  obtain ⟨_, hu, ⟨q, rfl⟩⟩ := mem_closure_iff_nhds.mp
    (denseRange_oldPoint (linearGroup R.val) (referenceCentre P j)) (_root_.interior U)
      (interior_mem_nhds.mpr hn)
  obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective (linearGroup R.val) q
  refine ⟨F w, ?_⟩
  rw [F.symm_apply_apply]
  exact (show oldPoint (linearGroup R.val)
      (OrbitSurface.projection (linearGroup R.val) w) ∈ U from interior_subset hu)

theorem centered_zero (b : ℍ) (hS : S • UpperHalfPlane.I = b) :
    sheet hr C E F S 0 = read hr C false (E (referenceProjection R (F.symm b))) := by
  have h : cayley UpperHalfPlane.I = 0 := by simp [cayley]
  rw [sheet, diskLift, ← h, disk_source, hS]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
