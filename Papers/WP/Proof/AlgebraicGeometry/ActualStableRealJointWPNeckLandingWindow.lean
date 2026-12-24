import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRawSubnet
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitNeighbourhoods

/-! A compact chart support traps an orbit neighbourhood over the retained smooth locus. -/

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

theorem landing_window {x : V₁} (hx : x ∈ U₁) [Smooth (Y₀(m₀ x)).prestable.projection]
    (W : Set (Q).Orbits) (hw : W ∈ 𝓝 ((Q).orbit ⟨i, x, hx⟩)) :
    ∃ (K : Set V₁) (A : Set (Q).Orbits), IsCompact K ∧
      (∀ y ∈ K, y ∈ U₁ ∧ Smooth (Y₀(m₀ y)).prestable.projection) ∧
      A ∈ 𝓝 ((Q).orbit ⟨i, x, hx⟩) ∧ IsClosed A ∧ A ⊆ W ∧
      ∀ w ∈ A, ∃ y ∈ K, ∃ hy : y ∈ U₁, w = (Q).orbit ⟨i,y,hy⟩ := by
  have hz : (c₀).symm (m₀ x) ∈ smoothOpen h (idx) := by
    change c₀ ((c₀).symm (m₀ x)) ∈ dom ∧ Smooth (Y₀(c₀ ((c₀).symm (m₀ x)))).prestable.projection
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨(F).mapsChart i hx,inferInstance⟩
  obtain ⟨v,_,hv⟩ := smooth_read h (idx) hz
  have ht := ((c₀).symm.continuous.tendsto _).comp ((F).analytic i x hx).continuousAt.tendsto
  let D := {y : V₁ | (y ∈ U₁ ∧ Smooth (Y₀(m₀ y)).prestable.projection) ∧
    ∀ hy : y ∈ U₁, (Q).orbit ⟨i,y,hy⟩ ∈ W}
  have hd : D ∈ 𝓝 x := by
    filter_upwards [(Q i).coordinates.isOpen.mem_nhds hx, ht.eventually hv, orbit_near h i hx hw]
      with y hy hs hy'
    refine ⟨⟨hy,?_⟩,hy'⟩
    have ha : Smooth (Y₀(c₀ ((c₀).symm (m₀ y)))).prestable.projection := hs.choose
    rwa [ContinuousLinearEquiv.apply_symm_apply] at ha
  obtain ⟨u,hu,hs,he⟩ := Pieces.cutoff_at (Q) i x hd (fun _ hy => hy.1.1)
  have hm : u.meets i x (1 / 2) := by
    have hp : 1 / 2 < u.weight x := by rw [he]; norm_num
    refine ⟨_, u.supported _ (lt_trans (by norm_num) hp).ne', hp, ?_⟩
    rw [hu]
    exact ⟨𝟙 _⟩
  have hb : ∀ w ∈ u.core, ∃ y ∈ u.support, ∃ hy : y ∈ U₁, w = (Q).orbit ⟨i,y,hy⟩ := by
    rintro _ ⟨y,rfl,w,hw₀,_,a⟩
    refine ⟨w,hw₀,(hs hw₀).1.1,?_⟩
    rw [hu] at a
    exact ((Q).orbit_eq _ _).mpr a
  refine ⟨u.support,u.core,u.compact,fun _ hy => (hs hy).1,
    u.core_neighbourhood (Drop.arrows h) _ hm,u.closed_core (Drop.arrows h),?_,hb⟩
  intro w h'
  obtain ⟨y,hy,hy',rfl⟩ := hb w h'
  exact (hs hy).2 hy'


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
