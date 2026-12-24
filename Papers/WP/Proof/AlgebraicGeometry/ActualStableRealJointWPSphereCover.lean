import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMovement
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingDiskCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingFilling

/-! The marked developing map takes finite values on every sheet. -/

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

def sheet (z : ℂ) := read hr C false (E (referenceProjection R (F.symm (diskLift S z))))

theorem finite_sheet (hE : ∀ j, E (referenceCentre P j) = marked hr j) (w : ℍ) :
    loc hr C false (read hr C false (E (referenceProjection R w))) =
      E (referenceProjection R w) := by
  have hn : E (referenceProjection R w) ≠ loc hr C true 0 := by
    rw [loc_infty, ← hE]
    intro h
    exact Sum.inl_ne_inr (E.injective h)
  obtain ⟨z, hz⟩ := (loc_range hr C false _).mpr hn
  rw [hz, read_loc]

theorem sheet_smooth (hE : ∀ j, E (referenceCentre P j) = marked hr j)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ F.symm))
    {z : ℂ} (hz : z ∈ 𝔻₀) : ContDiffAt ℂ 1 (sheet hr C E F S) z := by
  have h := read_analytic hr C false (sheet hr C E F S z)
  unfold sheet at h
  rw [finite_sheet hr P C E hE] at h
  have ht := (hF _).comp z (diskLift_smooth S hz)
  exact (h.comp z ht).contDiffAt.of_le (by simp)

theorem sheet_injective (hE : ∀ j, E (referenceCentre P j) = marked hr j)
    {z : ℂ} (hz : z ∈ 𝔻₀) :
    ∃ U ∈ 𝓝 z, InjOn (sheet hr C E F S) U := by
  obtain ⟨e, he, he'⟩ := (projection_local R) (F.symm (diskLift S z))
  have hh := F.symm.continuous.continuousAt.comp (diskLift_smooth S hz).continuousAt
  have h := hh.eventually (e.open_source.eventually_mem he)
  refine ⟨_, inter_mem (isOpen_ball.mem_nhds hz) h, ?_⟩
  intro a ha b hb hab
  have hk := congrArg (loc hr C false) hab
  unfold sheet at hk
  rw [finite_sheet hr P C E hE, finite_sheet hr P C E hE] at hk
  have hw := E.injective hk
  rw [he'] at hw
  have hu := F.symm.injective (e.injOn ha.2 hb.2 hw)
  rw [← diskRead_lift S ha.1, ← diskRead_lift S hb.1, hu]

theorem sheet_regular (hE : ∀ j, E (referenceCentre P j) = marked hr j)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ F.symm))
    (z : ℂ) (hz : z ∈ 𝔻₀) :
    AnalyticAt ℂ (sheet hr C E F S) z ∧ deriv (sheet hr C E F S) z ≠ 0 := by
  have hd : DifferentiableOn ℂ (sheet hr C E F S) 𝔻₀ := fun _ hw =>
    ((sheet_smooth hr P C E F S hE hF hw).differentiableAt one_ne_zero).differentiableWithinAt
  have ha := hd.analyticOnNhd isOpen_ball z hz
  obtain ⟨U, hu, hi⟩ := sheet_injective hr P C E F S hE hz
  exact ⟨ha, Uniformization.deriv_ne_zero_of_injOn ha hu hi⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
