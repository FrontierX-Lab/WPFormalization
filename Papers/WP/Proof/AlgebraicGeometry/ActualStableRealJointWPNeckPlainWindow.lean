import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlainLevel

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

theorem plain_window {x : V₁} (hx : x ∈ U₁)
    (hcount : ∃ S : Set (Physical.Object g (n + 1)), S.Countable ∧
      ∀ D, SamePlain (Y₁(x)) D → ∃ Z ∈ S, Nonempty (D ⟶ Z))
    (W : Set (Q).Orbits) (hw : W ∈ 𝓝 ((Q).orbit ⟨i, x, hx⟩)) :
    ∃ (K : Set V₁) (A : Set (Q).Orbits), IsCompact K ∧
      K ⊆ U₁ ∧
      A ∈ 𝓝 ((Q).orbit ⟨i, x, hx⟩) ∧ IsClosed A ∧ A ⊆ W ∧
      (∀ (y : V₁) (hy : y ∈ U₁), SamePlain (Y₁(x)) (Y₁(y)) →
        (Q).orbit ⟨i,y,hy⟩ ∈ A → (Q).orbit ⟨i,y,hy⟩ ∈ interior A) ∧
      ∀ w ∈ A, ∃ y ∈ K, ∃ hy : y ∈ U₁, w = (Q).orbit ⟨i,y,hy⟩ := by
  let _ := Drop.compact h
  let _ := orbit_hausdorff (Drop.arrows h)
  obtain ⟨S,hS,hplain⟩ := hcount
  obtain ⟨B,hB,hb'⟩ := orbit_list h hS
  obtain ⟨u,hu,hs,he⟩ := Pieces.cutoff_at (Q) i x ((Q i).coordinates.isOpen.mem_nhds hx)
    subset_rfl
  have hm : u.meets i x (1 / 2) := by
    have hp : 1 / 2 < u.weight x := by rw [he]; norm_num
    refine ⟨_, u.supported _ (lt_trans (by norm_num) hp).ne', hp, ?_⟩
    rw [hu]
    exact ⟨𝟙 _⟩
  have hb : ∀ w ∈ u.core, ∃ y ∈ u.support, ∃ hy : y ∈ U₁, w = (Q).orbit ⟨i,y,hy⟩ := by
    rintro _ ⟨y,rfl,w,hw₀,_,a⟩
    refine ⟨w,hw₀,hs hw₀,?_⟩
    rw [hu] at a
    exact ((Q).orbit_eq _ _).mpr a
  obtain ⟨A,hA,hcl,hsub,hsafe⟩ := safe_boundary _ _
    (inter_mem hw (u.core_neighbourhood (Drop.arrows h) _ hm)) B hB
  refine ⟨u.support,A,u.compact,hs,hA,hcl,hsub.trans inter_subset_left,?_,
    fun w hw => hb w (hsub hw).2⟩
  intro y hy h'
  obtain ⟨Z,hZ,hg⟩ := hplain _ h'
  exact hsafe _ (hb' ⟨i,y,hy⟩ Z hZ hg)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
