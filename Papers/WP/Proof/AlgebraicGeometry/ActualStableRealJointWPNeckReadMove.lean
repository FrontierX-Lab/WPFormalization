import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReadLifts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlainLimit

/-! Holonomy alignment under a change of lifted base point. -/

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


theorem carries_center (z w : I → ℍ) (v : I → Raw) (k : I → PSL2)
    (hk : Carries h l r z v k) {M : ℝ} (hw : ∀ᶠ j in L, dist (z j) (w j) ≤ M) :
    Carries h l r w v k := by
  intro B
  filter_upwards [hw,hk (M+B+M)] with j hj hj' a ha
  apply hj' a
  let g := (r j).val.hom a
  calc
    dist (z j) (g • z j) ≤ dist (z j) (g • w j) + dist (g • w j) (g • z j) :=
      dist_triangle _ _ _
    _ ≤ M+B+M := by
      rw [(isometry_smul ℍ g).dist_eq,dist_comm (w j) (z j)]
      exact add_le_add ((dist_triangle _ (w j) _).trans (add_le_add hj ha)) hj

theorem carries_move (z : I → ℍ) (v : I → Raw) (k : I → PSL2)
    (hk : Carries h l r z v k) (a : I → β) :
    Carries h l r (fun j => (r j).val.hom (a j) • z j) v
      (fun j => (v j).val.hom (a j) * k j * ((r j).val.hom (a j))⁻¹) := by
  intro B
  filter_upwards [hk B] with j hj b hb
  have he := hj ((a j)⁻¹*b*a j) (by
    rw [map_mul,map_mul,map_inv,mul_smul,mul_smul,
      ← (isometry_smul ℍ ((r j).val.hom (a j))).dist_eq,smul_inv_smul]
    exact hb)
  simp only [map_mul,map_inv] at he
  have h' := congrArg (fun t => (v j).val.hom (a j) * t * ((v j).val.hom (a j))⁻¹) he
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at h'
  rw [h']
  group

include hx hu in
theorem carries_unique (hn : 0 < n) (z : I → ℍ) {p : Plain (Y₀ x)}
    (hz : Reads h i l u r he z p) (v : I → Raw) (k k' : I → PSL2)
    (hk : Carries h l r z v k) (hk' : Carries h l r z v k') :
    ∀ᶠ j in L, k j = k' j := by
  obtain ⟨B,_,hb⟩ := ordinary_returns h i l u hx hu r he hn z
    (plain_regular h i p) (plain_avoids h i p) hz
  filter_upwards [hb,hk B,hk' B] with j hj h₁ h₂
  obtain ⟨a,b,hab,ha,hb⟩ := hj
  exact pair_conjugator h (r j) hab _ _ ((h₁ a ha).symm.trans (h₂ a ha))
    ((h₁ b hb).symm.trans (h₂ b hb))

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
