import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereCoordinatesFN

/-! Trace variation in a puncture coordinate for fixed homotopy class. -/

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

namespace Monodromy

local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
    (B : StableMarkedCurveFamily G₀ 0 3) [Smooth B.prestable.projection]

variable (E : CompleteSurface R.val ≃ₜ Surface h₃ B) (F : ℍ ≃ₜ ℍ) (S : SL(2, ℝ))

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
open WP.V5.Spectral.ActualCuspCountProof
local notation "Raw" => MarkedRepresentation P 0
local notation "M" => Surface h₃ B
local notation "flat₀" => loc h₃ B false
local notation "top₀" => loc h₃ B true 0
local notation "Root" => referenceCentre P (Fin.last 3)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open MeasureTheory
local notation "SL₂" => SL(2, ℝ)
variable {D : ReferencePants R P 0}

def carries (u : Raw) (L : ℍ ≃ₜ ℍ) : Prop :=
  ∀ (d : Deck R.val) z, L ((d : PSL2) • z) = u.val.hom d • L z

theorem smooth_rep (N : ClassicalFNCoordinates D 0) (a : ℂ)
    (r₀ : Raw) (b : ℍ) (r : ℂ → Raw) (L : ℂ → ℍ ≃ₜ ℍ)
    (G φ : ℂ → ℂ) (he : carries P r₀ F)
    (hg : ∀ z ∈ 𝔻₀, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hs : HasCompactSupport φ) (hc : ContDiff ℝ 1 φ)
    (hz : φ =ᶠ[𝓝 (G 0)] 0)
    (ho : ∀ (w : Deck R.val) (A : SL₂), proj A = r₀.val.hom w →
      ∀ j, G (diskOrbit b.toSL2R A b j) = G 0)
    (hu : ∀ᶠ y in 𝓝 a, carries P (r y) (L y) ∧
      LiftData G φ (y - a) (diskMove b.toSL2R (diskCenter F (L y) b) F (L y))) :
    ContDiffAt ℝ 1 (coords (intrinsicFN N) ∘ toMarkedClass ∘ r) a := by
  let H := fun y => diskMove b.toSL2R (diskCenter F (L y) b) F (L y)
  have hl : ∀ᶠ y in 𝓝 a, LiftData G φ (y - a) (H y) := hu.mono fun _ h => h.2
  have ht : AnalyticAt ℝ (fun y : ℂ => y - a) a := analyticAt_id.sub analyticAt_const
  obtain ⟨μ, d, hm⟩ := lift_family hg hs hc hz ht (sub_self a) hl
  apply coordinates_of_trace_lifts
  intro w A hA
  by_cases hw : w = 1
  · subst w
    apply (analyticAt_const (v := (4 : ℝ))).congr
    filter_upwards [hA] with y hy using (trace_square_one (ρ := (r y).val) hy).symm
  obtain ⟨A₀, hA₀⟩ := QuotientGroup.mk_surjective (r₀.val.hom w)
  change proj A₀ = r₀.val.hom w at hA₀
  refine trace_disk hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2 A
    (diskOrbit b.toSL2R A₀ b) (diskOrbit_mem _ _ _) (diskOrbit_ne _ F b he hw hA₀) ?_ ?_
  · intro j
    refine holomorphic_near ?_ hg hc ?_ hl
    · rw [mem_ball, dist_zero_right]
      exact diskOrbit_mem _ _ _ _
    rw [ho w A₀ hA₀ j]
    exact hz
  filter_upwards [hu, hA] with y hy hy'
  exact ⟨diskCenter F (L y) b, L y (F.symm b),
    diskMove_orbit _ _ F (L y) b he hy.1 hA₀ hy'⟩

end Monodromy
end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
