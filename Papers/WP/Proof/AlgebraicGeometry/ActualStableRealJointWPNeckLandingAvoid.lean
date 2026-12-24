import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLanding

/-! The moving puncture eventually lies outside every fixed compact set of the retained cover. -/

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

theorem avoids_near (z : I → V₁) {x : V₁} (hx : x ∈ U₁)
    (hz : Tendsto z H₀ (𝓝 x)) (hz' : ∀ j, z j ∈ U₁) (t : Fin n)
    (ht : (Drop.sectionAt h t).coord i ((c₁).symm x) = 0)
    (r : I → Raw) [∀ j, Smooth (Y₁(z j)).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(z j)) (r j))
    (u : I → V) {w : V} (hw : w ∈ Physical.smoothOpen h (idx))
    (hu : Tendsto u H₀ (𝓝 w)) (hy : c₀ w = m₀ x) (huj : ∀ j, c₀ (u j) = m₀ (z j))
    (s : I → Old) [∀ j, Smooth (Y₀(c₀ (u j))).prestable.projection]
    (f : ∀ j, UniformizedBy h (Y₀(c₀ (u j))) (s j)) {τ : Old}
    (hs : Tendsto s H₀ (𝓝 τ)) {K : Set ℍ} (hk : IsCompact K) :
    ∀ᶠ j in H₀, Avoiding h (s j) (r j) K := by
  classical
  suffices he : ∀ᶠ j in H₀, ∀ v ∈ K, plane h (idx) (f j) v ≠
      ((F) i).point (z j) ≫ (F).position i from
    he.mono fun j hj => avoiding_at h i (hz' j) (e j) (huj j) (f j) hj
  by_contra! he
  let N (j : I) (v : ℍ) := v ∈ K ∧ plane h (idx) (f j) v =
    ((F) i).point (z j) ≫ (F).position i
  let a := fun j => Classical.epsilon (N j)
  have hh : ∀ᶠ j in H₀, N j (a j) := he.mono fun _ hj => Classical.epsilon_spec hj
  obtain ⟨b, _, hb⟩ := compact_limit l hk (hh.mono fun _ hj => hj.1)
  apply no_cusp_limit h (idx) l u hw hu s f hs a ⟨b, hb⟩ t
  have hL : PointLimit (fun j => ((F) i).point (z j)) l (((F) i).point x) :=
    fun c => ((((F) i).regular x hx).self_of_nhds c).continuousAt.tendsto.comp hz
  refine ⟨_, inferInstance, (F).position i, _, _, hL, ?_, hh.mono fun _ hj => hj.2.symm⟩
  rw [landing_mark h i hx t ht, hy]


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
