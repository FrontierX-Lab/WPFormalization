import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReadGraph

/-! Existence of corresponding ordinary points from bidirectional holonomy alignment. -/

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

open Metric
local notation "σ₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "o" => IsLocalRing.closedPoint ℂ

attribute [local instance] PointedPrestableFamily.lfp PointedPrestableFamily.proper


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing Brody
open Physical.Surgery
local notation "β" => Deck (Subtype.val R₀)

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g n))
    {x : RealModel (WP.dimension g n)}
    (hx : complexify (WP.dimension g n) x ∈ (domains h i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)
variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (u j))).prestable.projection]
    (he : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (u j))) (r j))


variable (v : I → RealModel (WP.dimension g n)) {y : RealModel (WP.dimension g n)}
    (hy : complexify (WP.dimension g n) y ∈ (domains h i).coordinates.domain)
    (hv : Tendsto v (l : Filter I) (𝓝 y))
    (s : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (v j))).prestable.projection]
    (hf : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (v j))) (s j))

include hx hu in
theorem exists_read (p : Plain (Y₀ x)) : ∃ z : I → ℍ, Reads h i l u r he z p := by
  have hp : Plot (fun _ => p.val) 0 := by
    obtain ⟨T,hT,j,_,t,ht⟩ := through p.val
    exact ⟨T,hT,j,fun _ => t,Eventually.of_forall fun _ _ => analyticAt_const,
      Eventually.of_forall fun _ => ht⟩
  obtain ⟨d,hd,b,_,hb⟩ := plain_plot h i l u hx hu r he (fun _ => p) 0 hp
  exact ⟨fun j => b j 0,hb _ (mem_ball_self hd)⟩

include hx hu hy hv in
theorem corresponds_total (hn : 0 < n)
    (ha : ∀ (p : Plain (Y₀ x)) (z : I → ℍ), Reads h i l u r he z p →
      ∃ k : I → PSL2, Carries h l r z s k)
    (hb : ∀ (q : Plain (Y₀ y)) (w : I → ℍ), Reads h i l v s hf w q →
      ∃ k : I → PSL2, Carries h l s w r k)
    (p : Plain (Y₀ x)) : ∃ q : Plain (Y₀ y), Corresponds h i l u r he v s hf p q := by
  obtain ⟨z,hz⟩ := exists_read h i l u hx hu r he p
  obtain ⟨k,hk⟩ := ha p z hz
  obtain ⟨B,_,hB⟩ := ordinary_returns h i l u hx hu r he hn z
    (plain_regular h i p) (plain_avoids h i p) hz
  let w (j : I) := k j • z j
  have hB' : ∀ᶠ j in L, ∃ a b : β, ¬ Commute a b ∧
      dist (w j) ((s j).val.hom a • w j) ≤ B ∧
      dist (w j) ((s j).val.hom b • w j) ≤ B := by
    filter_upwards [hB,carries_distance h l r z s k hk B] with j hj hj'
    obtain ⟨a,b,hab,h₁,h₂⟩ := hj
    exact ⟨a,b,hab,(hj' a h₁).trans_le h₁,(hj' b h₂).trans_le h₂⟩
  obtain ⟨q,hq⟩ := reads_of_loops h i l v hy hv s hf w hB'
  obtain ⟨k',hk'⟩ := hb q w hq
  refine ⟨q,z,k,hz,hq,hk,?_⟩
  exact carries_back h i l u hx hu r he hn z (plain_regular h i p) (plain_avoids h i p)
    hz s k k' hk hk'

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
