import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableNode

/-! Limits of the same marked projections at nearby points in the upper half plane. -/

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

theorem follows {z w : I → ℍ} {p : Point X₀} (hc : Converges F₂
      ((L).comap Prod.fst ⊓ (𝓝 (0 : ℝ)).comap (fun t : I × ℍ => dist (z t.1) t.2)) p)
    (hd : Tendsto (fun j => dist (z j) (w j)) L (𝓝 0)) :
    Converges (fun j => plane h i (he j) (w j)) L p := by
  apply hc.along (t := fun j => (j,w j))
  exact tendsto_inf.mpr ⟨tendsto_comap_iff.mpr tendsto_id,tendsto_comap_iff.mpr hd⟩

include hx hu in
theorem stationary {z : I → ℍ} {a : ℍ} (hz : Tendsto z L (𝓝 a)) {p : Point X₀}
    (hc : Converges (fun j => plane h i (he j) (z j)) L p) :
    Converges (fun j => plane h i (he j) a) L p := by
  obtain ⟨q,hq⟩ := plane_near h i l u hx hu r he z
  have h : q = p := (centre_limit h i l u r he hq).unique pr hc
  subst q
  exact follows h i l u r he hq (tendsto_iff_dist_tendsto_zero.mp hz)

theorem fixed_germ {a : ℍ} {b : Point X₀} {z : ℂ}
    (ha : Converges (fun t : I × ℂ => plane h i (he t.1) (recenter a t.2))
      (L ×ˢ 𝓝 z) b) :
    Converges (fun j => plane h i (he j) (recenter a z)) L b :=
  ha.along (t := fun j => (j,z)) (tendsto_id.prodMk tendsto_const_nhds)

theorem reduce_zero (a : ℍ) : reduce a a = 0 := by
  have h := reduce_limit (z := fun _ : Unit => a) (t := fun _ : Unit => a) (l := 𝓝 ())
    (by simp)
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem reduce_near (a : ℍ) : Tendsto (reduce a) (𝓝 a) (𝓝 0) := by
  refine reduce_limit (z := fun _ : ℍ => a) (t := id) ?_
  simpa only [dist_self] using (tendsto_const_nhds (x := a)).dist (show Tendsto id (𝓝 a) (𝓝 a)
    from tendsto_id)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
