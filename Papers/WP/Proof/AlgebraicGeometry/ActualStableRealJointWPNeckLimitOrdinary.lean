import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLimitSpecialize
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceAll
import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeSmoothTest

/-! Ordinary comparisons on a smooth limiting fibre. -/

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
    (hx : x ∈ Physical.smoothOpen h i)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)

include hx hu in
theorem finite_ordinary :
    ∃ (b : I → Point X₀) (q : Point X₀), Converges b L q ∧
      q O ∈ (pr).smoothLocus ∧ (∀ t, q ≠ v₀ x ≫ marks t) ∧
      ∀ᶠ j in L, b j ≫ pr = v₀(u j) ∧ ∀ t, b j ≠ v₀(u j) ≫ marks t := by
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  let _ := hx.2
  obtain ⟨r',e⟩ := uniformizes h (Y₀ x)
  let q := plane h i (y := x) e UpperHalfPlane.I
  have hq : q ≫ pr = v₀ x := plane_base h i e _
  have ho : ∀ t, q ≠ (q ≫ pr) ≫ marks t := (plane_ordinary h i e UpperHalfPlane.I).2
  have hs : q O ∈ (pr).smoothLocus := Smoothing.fibre_smooth base (v₀ x) hx.2 q hq
  let _ : IsClosedImmersion (q ≫ pr) := by
    rw [hq]
    exact isClosedImmersion_of_comp_eq_id κ₀ _ ((domains h i).coordinates.ground_eq hx.1)
  have h₀ : PointLimit (fun j => v₀(u j)) L (q ≫ pr) := by
    rw [hq]
    exact near_base h i l u hx.1 hu
  obtain ⟨b,hb,hb'⟩ := Sheet.specialize_regular base q hs ho l h₀
  exact ⟨b,q,hb,hs,by rwa [hq] at ho,hb'⟩

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
