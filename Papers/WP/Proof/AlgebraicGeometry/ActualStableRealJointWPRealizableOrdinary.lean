import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableNormal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSparse

/-! No short loop in a varying uniformization can approach a smooth unmarked point. -/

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

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0


variable (i : Index (families h))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₀" y:max => Pieces.curve (domains h) i (c₀ y)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "v₀" y:max => LocalChart.point (FramedChart.coordinates (domains h i)) (c₀ y)
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Metric Brody WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "marks" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "O" => IsLocalRing.closedPoint ℂ
local notation "SL₂" => SL(2, ℝ)

attribute [local instance] finiteType PointedPrestableFamily.lfp PointedPrestableFamily.proper
local notation "κ₀" => StableMarkedFamilyOver.ground (Pieces.family (domains h) i)
local notation "p₀" => (pr) ≫ (κ₀)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (domains h i))

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g n))
    {x : RealModel (WP.dimension g n)}
    (hx : complexify (WP.dimension g n) x ∈ (domains h i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)

variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (u j))).prestable.projection]
    (he : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (u j))) (r j))
local notation "F" j:max => (plane h i (he j))

local notation "H" j:max => (whole h i (he j))
local notation "F₂" => (fun t : I × ℍ => plane h i (he (Prod.fst t)) (Prod.snd t))
local notation "disk" a:max j:max => (fun w : ℂ => plane h i (he j) (recenter (a j) w))

theorem centre_limit {z : I → ℍ} {p : Point X₀} (hc : Converges F₂
      ((L).comap Prod.fst ⊓ (𝓝 (0 : ℝ)).comap (fun t : I × ℍ => dist (z t.1) t.2)) p) :
    Converges (fun j => plane h i (he j) (z j)) L p := by
  apply hc.along (t := fun j => (j,z j))
  exact tendsto_inf.mpr ⟨tendsto_comap_iff.mpr tendsto_id,
    tendsto_comap_iff.mpr (by simp [Function.comp_def])⟩

include hx hu in
theorem not_short (z : I → ℍ) (p : Point X₀) (hp : p O ∈ (pr).smoothLocus)
    (ho : ∀ t, p ≠ v₀ x ≫ marks t)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p)
    (c : ∀ j, Δ(r j)) (hb : ∀ᶠ j in L, c j ∈ primitiveParabolics (Δ(r j)))
    (hd : Tendsto (fun j => dist (z j) ((c j : SL₂) • z j)) L (𝓝 0)) : False := by
  obtain ⟨q,hq⟩ := plane_near h i l u hx hu r he z
  have hq' : q = p := (centre_limit h i l u r he hq).unique pr hc
  subst q
  let w j := (c j : SL₂) • z j
  have hw : ∀ᶠ j in L, plane h i (he j) (z j) = plane h i (he j) (w j) := by
    refine Eventually.of_forall fun j => ?_
    exact congrArg (fun y => whole h i (he j) (oldPoint (Δ(r j)) y))
      (OrbitSurface.projection_smul (Δ(r j)) (c j) (z j)).symm
  obtain ⟨j,hj,hj'⟩ := (hb.and (sparse h i l u hx hu r he z w hd hw p hp ho hq)).exists
  exact hj.1 (IsCancelSMul.right_cancel (c j) 1 (z j)
    (hj'.symm.trans (one_smul _ _).symm))

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
