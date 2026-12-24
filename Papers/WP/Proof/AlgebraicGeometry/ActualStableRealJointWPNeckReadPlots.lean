import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReadGraph

/-! The limiting alignment carries holomorphic disks to holomorphic disks. -/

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

open IsManifold
include hx hu hy hv in
theorem corresponds_plots (hn : 0 < n)
    (ha : ∀ (p : Plain (Y₀ x)) (z : I → ℍ), Reads h i l u r he z p →
      ∃ k : I → PSL2, Carries h l r z s k)
    (e : Plain (Y₀ x) → Plain (Y₀ y))
    (he' : ∀ p, Corresponds h i l u r he v s hf p (e p)) : MapsPlots e := by
  intro a w hw
  obtain ⟨d,hd,b,hb,hb'⟩ := plain_plot h i l u hx hu r he a w hw
  let z (j : I) := b j w
  obtain ⟨k,hk⟩ := ha (a w) z (hb' w (mem_ball_self hd))
  obtain ⟨δ,hδ,hδ',hδ''⟩ := joint_schwarz hd w one_pos
  let B (j : I) (t : ℂ) := k j • b j t
  refine plain_limit h i l v hy hv s hf (fun t => e (a t)) w hδ B ?_ ?_
  · filter_upwards [hb] with j hj t ht
    have hsm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun y : ℍ => k j • y) := by
      obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (k j)
      rw [← hA]
      exact UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A) (by simp)
    exact (hsm _).comp t (hj t (ball_subset_ball hδ' ht))
  intro t ht
  apply corresponds_reads h i l u hx hu r he v hy hv s hf hn (he' (a t))
    (fun j => b j t) k (hb' t (ball_subset_ball hδ' ht))
  apply carries_center h l r z _ s k hk (M := 1)
  filter_upwards [hb] with j hj
  rw [dist_comm]
  exact (hδ'' t ht _ hj).le

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
