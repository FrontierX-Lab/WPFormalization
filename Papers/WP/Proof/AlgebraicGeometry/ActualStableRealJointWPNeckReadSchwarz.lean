import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReadLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingPeriod

/-! The distance between two shrinking disk parameters tends to zero uniformly in the lift. -/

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


open IsManifold WP.Geometry.HyperbolicArea

theorem joint_schwarz {d : ℝ} (hd : 0 < d) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ d ∧ ∀ z ∈ ball w δ, ∀ b : ℂ → ℍ,
      (∀ t ∈ ball w d, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ b t) → dist (b z) (b w) < ε := by
  have ht : 0 < Real.tanh (ε / 2) := by
    simpa using (tanh_lt_tanh_iff 0 (ε / 2)).mpr (half_pos hε)
  refine ⟨_,mul_pos ht hd,mul_le_of_le_one_left hd.le (Real.tanh_lt_one _).le,?_⟩
  intro z hz b hb
  have hz' := (div_lt_iff₀ hd).mpr (mem_ball.mp hz)
  have hs := mem_ball.mpr ((div_lt_one hd).mp (hz'.trans (Real.tanh_lt_one _)))
  have hg : DifferentiableOn ℂ (fun t => (b t : ℂ)) (ball w d) := by
    intro t ht
    have ha := (UpperHalfPlane.contMDiff_coe _).comp t (hb t ht)
    exact (ha.contDiffAt.differentiableAt (by simp)).differentiableWithinAt
  exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp
    ((tanh_lt_tanh_iff _ _).mp ((schwarz_cusp hd hg hs).trans_lt hz'))

theorem joint_distance {d : ℝ} (hd : 0 < d) (w : ℂ) (a c : I → ℂ)
    (ha : Tendsto a L (𝓝 w)) (hc : Tendsto c L (𝓝 w)) (b : I → ℂ → ℍ)
    (hb : ∀ᶠ j in L, ∀ t ∈ ball w d, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (b j) t) :
    Tendsto (fun j => dist (b j (a j)) (b j (c j))) L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,_,h⟩ := joint_schwarz hd w (half_pos hε)
  filter_upwards [hb,ha.eventually (ball_mem_nhds _ hδ),hc.eventually (ball_mem_nhds _ hδ)]
    with j hj h₁ h₂
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact (dist_triangle_right _ _ (b j w)).trans_lt
    ((add_lt_add (h _ h₁ _ hj) (h _ h₂ _ hj)).trans_eq (add_halves ε))

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
