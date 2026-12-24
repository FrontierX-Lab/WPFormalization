import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReturnPair

/-! One alignment on all bounded return sets, and its uniqueness at regular limits. -/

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


local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "l₀" => (thinFilter l : Filter (ℝ × I))

def Carries (z : I → ℍ) (v : I → Raw) (k : I → PSL2) : Prop :=
  ∀ B : ℝ, ∀ᶠ j in (l : Filter I), ∀ a : β,
    dist (z j) ((r j).val.hom a • z j) ≤ B →
      (v j).val.hom a = k j * (r j).val.hom a * (k j)⁻¹

include hx hu in
theorem carries_uniform (hn : 0 < n) (z : I → ℍ) {p : Point X₀}
    (hp : p o ∈ (pr).smoothLocus) (ho : ∀ t, p ≠ v₀ x ≫ (σ₀) t)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p)
    (v : I → Raw)
    (hv : ∀ B : ℝ, ∀ᶠ j in L, ∃ k : PSL2, ∀ a : β,
      dist (z j) ((r j).val.hom a • z j) ≤ B →
        (v j).val.hom a = k * (r j).val.hom a * k⁻¹) :
    ∃ k : I → PSL2, Carries h l r z v k := by
  obtain ⟨B,_,hB⟩ := ordinary_returns h i l u hx hu r he hn z hp ho hc
  let S (j : I) (k : PSL2) := ∀ a : β, dist (z j) ((r j).val.hom a • z j) ≤ B →
    (v j).val.hom a = k * (r j).val.hom a * k⁻¹
  let k (j : I) := Classical.epsilon (S j)
  refine ⟨k,fun D => ?_⟩
  filter_upwards [hB,hv B,hv (max B D)] with j hj h₁ h₂ d hd
  obtain ⟨a,b,hab,ha,hb⟩ := hj
  obtain ⟨w,hw⟩ := h₂
  have he' : S j (k j) := Classical.epsilon_spec (p := S j) h₁
  have he'' (c : β) (hc : dist (z j) ((r j).val.hom c • z j) ≤ B) :=
    (he' c hc).symm.trans (hw c (le_max_of_le_left hc))
  rw [pair_conjugator h (r j) hab (k j) w (he'' _ ha) (he'' _ hb)]
  exact hw _ (le_max_of_le_right hd)

theorem carries_distance (z : I → ℍ) (v : I → Raw) (k : I → PSL2)
    (hk : Carries h l r z v k) (B : ℝ) :
    ∀ᶠ j in L, ∀ a : β, dist (z j) ((r j).val.hom a • z j) ≤ B →
      dist (k j • z j) ((v j).val.hom a • k j • z j) = dist (z j) ((r j).val.hom a • z j) := by
  filter_upwards [hk B] with j hj a ha
  rw [hj a ha,mul_smul,inv_smul_smul,mul_smul,(isometry_smul ℍ (k j)).dist_eq]

include hx hu in
theorem carries_back (hn : 0 < n) (z : I → ℍ) {p : Point X₀}
    (hp : p o ∈ (pr).smoothLocus) (ho : ∀ t, p ≠ v₀ x ≫ (σ₀) t)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p)
    (v : I → Raw) (k k' : I → PSL2) (hk : Carries h l r z v k)
    (hk' : Carries h l v (fun j => k j • z j) r k') :
    Carries h l v (fun j => k j • z j) r (fun j => (k j)⁻¹) := by
  obtain ⟨B,_,hB⟩ := ordinary_returns h i l u hx hu r he hn z hp ho hc
  intro D
  filter_upwards [hB,hk B,hk' B,hk' D,carries_distance h l r z v k hk B] with
    j hj h₀ h₁ h₂ h₃ d hd
  obtain ⟨a,b,hab,ha,hb⟩ := hj
  have he' (c : β) (hc : dist (z j) ((r j).val.hom c • z j) ≤ B) :
      Commute (k' j * k j) ((r j).val.hom c) := by
    have h := h₁ c ((h₃ c hc).trans_le hc)
    rw [h₀ c hc] at h
    change _ * _ = _ * _
    conv_rhs => rw [h]
    group
  have he'' := eq_inv_of_mul_eq_one_left (pair_centralizer h (r j) hab _
    (he' _ ha) (he' _ hb))
  simpa only [he''] using h₂ d hd

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
