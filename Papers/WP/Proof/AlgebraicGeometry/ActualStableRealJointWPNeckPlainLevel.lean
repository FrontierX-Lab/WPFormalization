import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkedAlignment

/-! Choosing a regular level avoiding a countable set of nodal identifications. -/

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


theorem safe_boundary {Y : Type} [TopologicalSpace Y] [NormalSpace Y] [T1Space Y]
    (x : Y) (W : Set Y) (hW : W ∈ 𝓝 x) (B : Set Y) (hB : B.Countable) :
    ∃ A ∈ 𝓝 x, IsClosed A ∧ A ⊆ W ∧ ∀ b ∈ B, b ∈ A → b ∈ interior A := by
  obtain ⟨f,h₀,hOne,_⟩ :=
    exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl
      isClosed_singleton (Set.disjoint_singleton_right.mpr
        (show x ∉ (interior W)ᶜ by simpa only [notMem_compl_iff] using
          mem_interior_iff_mem_nhds.mpr hW))
  have hx : f x = 1 := hOne (mem_singleton x)
  obtain ⟨t,⟨ht,ht'⟩,hn⟩ := dense_iff_inter_open.mp ((hB.image f).dense_compl ℝ)
    (Ioo 0 1) isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  let A := {y | t ≤ f y}
  have hA (y : Y) (hy : t < f y) : A ∈ 𝓝 y :=
    (f.continuous.tendsto _).eventually (le_mem_nhds hy)
  refine ⟨A,hA _ (by rwa [hx]),isClosed_le continuous_const f.continuous,?_,?_⟩
  · intro y hy
    apply interior_subset
    by_contra h'
    have he : f y = 0 := h₀ h'
    exact ht.not_ge (le_trans hy he.le)
  intro b hb ha
  have hne : f b ≠ t := fun he => hn ⟨b,hb,he⟩
  exact mem_interior_iff_mem_nhds.mpr (hA b (lt_of_le_of_ne ha hne.symm))

theorem orbit_list {S : Set (Physical.Object g (n + 1))} (hS : S.Countable) :
    ∃ B : Set (Q).Orbits, B.Countable ∧ ∀ p : (Q).Objects, ∀ Z ∈ S,
      Nonempty ((Q).objectCurve p ⟶ Z) → (Q).orbit p ∈ B := by
  let B (Z : Physical.Object g (n + 1)) :=
    (Q).orbit '' {p | Nonempty ((Q).objectCurve p ⟶ Z)}
  have hb (Z : Physical.Object g (n + 1)) : (B Z).Subsingleton := by
    rintro _ ⟨p,⟨a⟩,rfl⟩ _ ⟨q,⟨b⟩,rfl⟩
    exact ((Q).orbit_eq p q).mpr ⟨a ≫ inv b⟩
  refine ⟨⋃ Z ∈ S, B Z,hS.biUnion fun Z _ => (hb Z).countable,?_⟩
  intro p Z hZ hp
  exact mem_biUnion hZ ⟨p,hp,rfl⟩

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
