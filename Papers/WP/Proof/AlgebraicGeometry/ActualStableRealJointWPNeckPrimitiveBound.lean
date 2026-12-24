import Papers.WP.Proof.Geometry.CompactConvexNoParabolic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSmallStep
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBoundedCell

/-! Uniformly short based returns on an arbitrary punctured marked surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable



open Metric WP.Geometry.HyperbolicMargulis
local notation "SL₂" => SL(2, ℝ)
local notation "o₀" => UpperHalfPlane.I

open OrbitSurface WP.Geometry.HyperbolicCusps ConvexDomain
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)

theorem far_point (hn : 0 < n) (ρ : Raw) (z : ℍ) (B : ℝ) :
    ∃ w : ℍ, B ≤ dist (OrbitSurface.projection (Δ ρ) z) (OrbitSurface.projection (Δ ρ) w) := by
  by_contra! hw
  let Γ := Δ ρ
  let p := OrbitSurface.projection Γ
  have hc : IsCompact (p '' closedBall z B) :=
    (isCompact_closedBall z B).image (OrbitSurface.continuous_projection Γ)
  have he : p '' closedBall z B = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective Γ y
    obtain ⟨c,hc⟩ := exists_dist_projection_eq Γ z w
    exact ⟨c • w,mem_closedBall.mpr ((dist_comm _ _).trans_le (hc.symm.trans_le (hw w).le)),
      OrbitSurface.projection_smul Γ c w⟩
  rw [he] at hc
  have ht : IsCompact (imageDomain Γ univ) := by rwa [imageDomain_univ]
  have h₀ := isEmpty_parabolicCuspClass Γ univ o₀ (univInvariant Γ)
    univGeodesicallyConvex (mem_univ _) ht
  exact h₀.false (Quotient.mk (parabolicCuspSetoid Γ) (word ρ ⟨0,hn⟩))

theorem bounded_primitive (hn : 0 < n) :
    ∃ B : ℝ, ∀ (ρ : Raw) (C : Physical.Object g n) (_ : Smooth C.prestable.projection)
      (_ : UniformizedBy h C ρ) (z : ℍ),
      ∃ c : Δ ρ, basicMotion (Δ ρ) c ∧ dist z (c • z) ≤ B := by
  obtain ⟨D,hD⟩ := uniform_steps h zero_lt_one
  refine ⟨D + 2 + D,fun ρ C hs e z => ?_⟩
  obtain ⟨w,hw⟩ := far_point h hn ρ z D
  obtain ⟨v,hv,c,hc,ht⟩ := hD ρ C hs e z w hw
  refine ⟨c,hc,(dist_triangle4 z v (c • v) _).trans ?_⟩
  have hm : dist (c • v) (c • z) = dist v z := (isometry_smul ℍ c.val).dist_eq _ _
  exact add_le_add (add_le_add hv (by linarith)) (hm.trans_le ((dist_comm v z).trans_le hv))

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
