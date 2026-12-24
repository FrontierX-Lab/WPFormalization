import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRawPoint

/-! Compact chart extraction with representatives in the restricted atlas. -/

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

theorem orbit_near {x : V₁} (hx : x ∈ U₁) {W : Set (Q).Orbits}
    (hw : W ∈ 𝓝 ((Q).orbit ⟨i, x, hx⟩)) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U₁, (Q).orbit ⟨i,y,hy⟩ ∈ W := by
  have hV : (fun y : ↥(U₁) => (Q).orbit ⟨i,y⟩) ⁻¹' W ∈ 𝓝 (⟨x, hx⟩ : ↥(U₁)) :=
    ((Q).orbit_continuous.comp continuous_sigmaMk).continuousAt.preimage_mem_nhds hw
  filter_upwards [(Q i).coordinates.isOpen.isOpenMap_subtype_val.image_mem_nhds hV] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact fun _ => hz

theorem raw_subnet (r : I → Raw) :
    ∃ (k : Index (families h₁)) (u : I → RealModel (WP.dimension g (n + 1)))
      (x : RealModel (WP.dimension g (n + 1))),
      c₁ x ∈ (Q k).coordinates.domain ∧ Tendsto u H₀ (𝓝 x) ∧
      ∀ᶠ j in H₀, c₁ (u j) ∈ (Q k).coordinates.domain ∧
        ∃ (hs : u j ∈ smoothOpen h₁ k),
          @UniformizedBy g (n + 1) h₁ ((Q).curve k (c₁ (u j))) hs.2 (r j) := by
  classical
  obtain ⟨t,ht⟩ := Ultrafilter.eventually_exists_iff.mp
    (Eventually.of_forall (f := H₀) fun j => raw_cover h (Drop.cover h) (r j))
  let B := (Drop.cover h).piece t
  let v (j : I) := Classical.epsilon fun z => z ∈ B.support ∧
    ∃ _ : Smooth ((Q).curve B.target z).prestable.projection,
      UniformizedBy h₁ ((Q).curve B.target z) (r j)
  have hv : ∀ᶠ j in H₀, v j ∈ B.support ∧
      ∃ _ : Smooth ((Q).curve B.target (v j)).prestable.projection,
        UniformizedBy h₁ ((Q).curve B.target (v j)) (r j) :=
    ht.mono fun _ hj => Classical.epsilon_spec hj
  obtain ⟨z,hz,hv'⟩ := B.compact.ultrafilter_le_nhds' (l.map v) (hv.mono fun _ hj => hj.1)
  have hm : Tendsto v H₀ (𝓝 z) := hv'
  refine ⟨B.target,(c₁).symm ∘ v,(c₁).symm z,?_,((c₁).symm.continuous.tendsto _).comp hm,?_⟩
  · rw [ContinuousLinearEquiv.apply_symm_apply]
    exact B.inside hz
  filter_upwards [hv] with j hj
  obtain ⟨hu,hs,hj⟩ := hj
  have hb : ∃ _ : Smooth ((Q).curve B.target (c₁ ((c₁).symm (v j)))).prestable.projection,
      UniformizedBy h₁ ((Q).curve B.target (c₁ ((c₁).symm (v j)))) (r j) := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hs,hj⟩
  have hc : c₁ ((c₁).symm (v j)) ∈ (Q B.target).coordinates.domain := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact B.inside hu
  exact ⟨hc,⟨((Drop.select h).choose B.target).inside hc,hb.choose⟩,hb.choose_spec⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
