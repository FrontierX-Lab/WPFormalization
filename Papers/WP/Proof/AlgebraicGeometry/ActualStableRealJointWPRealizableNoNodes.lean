import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableSeparate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableWitness

/-! Limits of algebraic realizations of convergent complete marked representations are smooth. -/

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
open Physical Realizable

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

attribute [local instance] PointedPrestableFamily.lfp

theorem no_nodes
    {I : Type} (l : Ultrafilter I) (u : I → V₀) {x : V₀}
    (hx : c₀ x ∈ (domains h i).coordinates.domain) (hu : Tendsto u (l : Filter I) (𝓝 x))
    (r : I → Raw) {r₀ : Raw} (hr : Tendsto r (l : Filter I) (𝓝 r₀))
    (he : ∀ᶠ j in (l : Filter I), ∃ hs : u j ∈ smoothOpen h i,
      @UniformizedBy g n h (Y₀(u j)) hs.2 (r j)) :
    Smooth (Y₀ x).prestable.projection := by
  by_contra hn
  let S := {j : I | ∃ hs : u j ∈ smoothOpen h i, @UniformizedBy g n h (Y₀(u j)) hs.2 (r j)}
  let ι : S → I := Subtype.val
  have hi : Function.Injective ι := Subtype.val_injective
  have hs : Set.range ι ∈ l := by
    rw [show Set.range ι = S from Subtype.range_coe]
    exact he
  let k := l.comap hi hs
  have ht : Tendsto ι (k : Filter S) (l : Filter I) := by
    unfold k
    rw [Ultrafilter.coe_comap]
    exact tendsto_comap
  let _ : ∀ j : S, Smooth (Y₀(u (ι j))).prestable.projection :=
    fun j => j.property.choose.2
  have hh : ∀ j : S, UniformizedBy h (Y₀(u (ι j))) (r (ι j)) :=
    fun j => j.property.choose_spec
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  obtain ⟨a,b,p,q,ha,hb,hp,hq,ho,he'⟩ := witnesses base k
    (near_base h i k (fun j => u (ι j)) hx (hu.comp ht)) hn
  exact separated_points h i k (fun j => u (ι j)) hx (hu.comp ht) (fun j => r (ι j)) hh (hr.comp ht)
    a b p q ha hb hp hq ho he'

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
