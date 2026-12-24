import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLandingOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizes

/-! Represent every uniformized surface in the smaller atlas and recover its marked fibre. -/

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

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Brody

open Tail Fibre.Position SepTree.Cutting
variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Index (families (stable_succ h)))
local notation "h₁" => stable_succ h
local notation "F" => Drop.forget h
local notation "Q" => Drop.source h
local notation "P" => domains h
local notation "D₀" => Projection.model (stableSystem h) Q i
local notation "L" => ComparisonChart.span (Landing.chart ((F) i))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₁" x:max => Pieces.curve Q i x
local notation "Y₀" y:max => Pieces.curve P idx y
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P idx)
local notation "o₁" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P idx)) y
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Old" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "SL₂" => SL(2, ℝ)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
attribute [local instance] PointedPrestableFamily.proper

local notation "V₁" => Model (WP.dimension g (n + 1))
local notation "V₀" => Model (WP.dimension g n)
local notation "U₁" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "m₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)

local notation "V" => RealModel (WP.dimension g n)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (P idx))
variable {I : Type} (l : Ultrafilter I)
local notation "H₀" => (l : Filter I)

open Physical Physical.Surgery WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Developing.Mirror WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

theorem carry_uniformization {Y Z : StableMarkedCurveFamily k₀ g n}
    (a : Y ⟶ Z) [Smooth Y.prestable.projection] {r : Old}
    (e : UniformizedBy h Y r) :
    ∃ _ : Smooth Z.prestable.projection, UniformizedBy h Z r := by
  obtain ⟨K,hK⟩ := e
  let _ := smooth_transfer a (by infer_instance)
  let c := Groupoid.inv a
  refine ⟨inferInstance,(analyticTransport h c).trans K,?_⟩
  intro m
  change K (transport h c (marked h m)) = _
  rw [transport_marked,hK]

theorem raw_cover {N : ℕ} (U : (Q).FiniteCover N) (r : Raw) :
    ∃ t : Fin N, ∃ z ∈ (U.piece t).support, ∃ _ : Smooth
      ((Q).curve (U.piece t).target z).prestable.projection,
      UniformizedBy h₁ ((Q).curve (U.piece t).target z) r := by
  obtain ⟨Y,hY,hK⟩ := algebraizes h₁ r
  obtain ⟨j,y,hy,⟨e⟩⟩ := (Q).covers (atlas h₁) Y
  obtain ⟨t,ht⟩ := U.covers j y hy
  obtain ⟨z,hz,_,⟨b⟩⟩ := (U.piece t).active_iff.mp ht
  exact ⟨t,z,hz,carry_uniformization h₁ (e ≫ b) hK⟩

theorem raw_orbit (r : Raw) : ∃ o : (Q).Objects,
    ∃ _ : Smooth ((Q).objectCurve o).prestable.projection,
      UniformizedBy h₁ ((Q).objectCurve o) r := by
  obtain ⟨j,z,hz,hj⟩ := raw_cover h (Drop.cover h) r
  let B := (Drop.cover h).piece j
  exact ⟨⟨B.target,z,B.inside hz⟩,hj⟩

def rawPoint (r : Raw) : (Q).Orbits := (Q).orbit (raw_orbit h r).choose

theorem rawPoint_eq {r u : Raw} {z : V₁} (hz : z ∈ U₁)
    [Smooth (Y₁(z)).prestable.projection] (e : UniformizedBy h₁ (Y₁(z)) u)
    (he : toModuli r = toModuli u) :
    rawPoint h r = (Q).orbit ⟨i, z, hz⟩ := by
  obtain ⟨_,f⟩ := (raw_orbit h r).choose_spec
  exact ((Q).orbit_eq _ _).mpr (labelled_iso h₁ f e he)

theorem rawPoint_lift {r : Raw} {z : V₁} (hz : z ∈ U₁)
    (he : rawPoint h r = (Q).orbit ⟨i, z, hz⟩) :
    ∃ _ : Smooth (Y₁(z)).prestable.projection, UniformizedBy h₁ (Y₁(z)) r := by
  obtain ⟨_,f⟩ := (raw_orbit h r).choose_spec
  obtain ⟨a⟩ := ((Q).orbit_eq _ _).mp he
  exact carry_uniformization h₁ a f


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
