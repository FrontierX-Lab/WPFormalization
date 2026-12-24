import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableOrdinary

/-! Passage across a bounded shell near a marked section. -/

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

theorem one_mark (c : ∀ j, Δ(r j)) (hb : ∀ᶠ j in L, c j ∈ primitiveParabolics (Δ(r j))) :
    ∃ t, ∀ᶠ j in L, ∃ h' : c j ∈ primitiveParabolics (Δ(r j)),
      newPoint (Δ(r j)) (Quotient.mk (parabolicCuspSetoid (Δ(r j))) ⟨c j, h'⟩) =
        markedCentre (r j) t := by
  suffices ha : ∀ᶠ j in L, ∃ t, ∃ h' : c j ∈ primitiveParabolics (Δ(r j)),
      newPoint (Δ(r j)) (Quotient.mk (parabolicCuspSetoid (Δ(r j))) ⟨c j, h'⟩) =
        markedCentre (r j) t by
    obtain ⟨t,ht⟩ := frequently_exists.mp ha.frequently
    exact ⟨t,Ultrafilter.frequently_iff_eventually.mp ht⟩
  filter_upwards [hb] with j hj
  obtain ⟨t,ht⟩ := (ends (r j)).surjective
    (Quotient.mk (parabolicCuspSetoid (Δ(r j))) ⟨c j,hj⟩)
  exact ⟨t,hj,congrArg (newPoint (Δ(r j))) ht.symm⟩

include hx hu in
theorem crossing (z : I → ℍ) (c : ∀ j, Δ(r j)) (t : Fin n)
    (ht : ∀ᶠ j in L, ∃ h' : c j ∈ primitiveParabolics (Δ(r j)),
      newPoint (Δ(r j)) (Quotient.mk (parabolicCuspSetoid (Δ(r j))) ⟨c j, h'⟩) =
        markedCentre (r j) t)
    {W : Scheme.{0}} [IsAffine W] (k : W ⟶ X₀) [IsOpenImmersion k] (B : ℝ)
    (hm : (v₀ x ≫ marks t) ∈ box (p₀) k B)
    (hz : ∀ᶠ j in L, plane h i (he j) (z j) ∉ box (p₀) k B) :
    ∃ w : I → ℍ, ∀ᶠ j in L,
      dist (w j) ((c j : SL₂) • w j) < 2 * dist (z j) ((c j : SL₂) • z j) ∧
      plane h i (he j) (w j) ∈ box (p₀) k (B+1) ∧
      plane h i (he j) (w j) ∉ box (p₀) k B := by
  classical
  have ha : Converges (fun j => v₀(u j) ≫ marks t) L (v₀ x ≫ marks t) :=
    ⟨_,inferInstance,marks t,_,_,near_base h i l u hx hu,rfl,Eventually.of_forall fun _ => rfl⟩
  let Q (j : I) (w : ℍ) :=
    dist w ((c j : SL₂) • w) < 2 * dist (z j) ((c j : SL₂) • z j) ∧
      plane h i (he j) w ∈ box (p₀) k (B+1) ∧ plane h i (he j) w ∉ box (p₀) k B
  refine ⟨fun j => Classical.epsilon (Q j),?_⟩
  filter_upwards [ht,hz,box_near (p₀) k B ha hm,near_ground h i l u hx hu] with j hj hj' h₁ h₂
  obtain ⟨hb,he'⟩ := hj
  have hg (q) : whole h i (he j) q ≫ pr ≫ κ₀ = 𝟙 _ := by
    rw [← Category.assoc,whole_base,h₂]
  refine Classical.epsilon_spec (p := Q j) ?_
  refine cross_cusp (p₀) k B (Δ(r j)) pr ⟨c j,hb⟩ (whole h i (he j))
    (whole_limit h i (he j)) hg (z j) hj' ?_
  rw [he',whole_mark]
  exact h₁

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
