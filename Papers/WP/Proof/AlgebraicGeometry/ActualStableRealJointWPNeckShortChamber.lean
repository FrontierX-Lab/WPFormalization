import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckShort
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLength
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBoundedNode
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnPatch

/-! On every bounded disk above a regular limit point a shrinking seam is absent. -/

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

open WP.V5.Local.WeilPetersson Axial Axial.AxisClassification Axial.Classification
private theorem positive_trace (r : Raw) (a : β) (hp : 0 < physicalLength (r.val.hom a)) :
    2 < |Matrix.trace (lift r a).val.val| := by
  let A := (lift r a).val
  have he : physicalLength (r.val.hom a) = translationLength A := by
    unfold physicalLength translationLength
    simp only [A,lift_smul]
  rw [he] at hp
  have ht : 2 < |Matrix.trace A.val| := by
    by_contra! h₀
    rcases h₀.lt_or_eq with h₁'|h₂
    · obtain ⟨z,hz⟩ := exists_fixedPoint_of_abs_trace_lt_two A h₁'
      have hz' := translationLength_le_displacement A z
      rw [hz,dist_self] at hz'
      exact hp.not_ge hz'
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp h₂ with h₃|h₃
    · obtain ⟨z,hz⟩ := exists_small_displacement_of_trace_two A h₃ _ hp
      exact hz.not_ge (translationLength_le_displacement A z)
    have hn : Matrix.trace (-A).val = 2 := by simpa using congrArg Neg.neg h₃
    obtain ⟨z,hz⟩ := exists_small_displacement_of_trace_two (-A) hn _ hp
    rw [neg_smul] at hz
    exact hz.not_ge (translationLength_le_displacement A z)
  exact ht

include hx hu in
theorem short_chamber (z : I → ℍ) {p : Point X₀}
    (hp : p o ∈ (pr).smoothLocus)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p)
    (a : I → β) (ha : ∀ᶠ j in L, 0 < physicalLength ((r j).val.hom (a j)))
    (hl : Tendsto (fun j => physicalLength ((r j).val.hom (a j))) L (𝓝 0))
    (B : ℝ) :
    ∀ᶠ j in L, ∀ y ∈ closedBall (z j) B, ∀ d : β,
      physicalLength ((r j).val.hom (a j)) <
        dist ((r j).val.hom d • y) ((r j).val.hom (a j) • (r j).val.hom d • y) := by
  classical
  by_contra! hb
  let Q := fun (j : I) (y : ℍ) (d : β) => y ∈ closedBall (z j) B ∧
    dist ((r j).val.hom d • y) ((r j).val.hom (a j) • (r j).val.hom d • y) ≤
      physicalLength ((r j).val.hom (a j))
  have hm (j : I) : ∃ y d, (∃ u e, Q j u e) → Q j y d := by
    by_cases he : ∃ u e, Q j u e
    · obtain ⟨u,e,h⟩ := he
      exact ⟨u,e,fun _ => h⟩
    exact ⟨z j,1,fun h => (he h).elim⟩
  choose w d hm' using hm
  have hw : ∀ᶠ j in L, Q j (w j) (d j) := by
    filter_upwards [hb] with j hj
    obtain ⟨u,hu,e,hh⟩ := hj
    exact hm' j ⟨u,e,hu,hh⟩
  let b (j : I) := (r j).val.hom (d j) • w j
  let c (j : I) := lift (r j) (a j)
  have ht : ∀ᶠ j in L, 2 < |Matrix.trace (c j).val.val| :=
    ha.mono fun j hj => positive_trace h (r j) (a j) hj
  have hh : Tendsto (fun j => dist (b j) ((c j).val • b j)) L (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun j => dist_nonneg) ?_
    filter_upwards [hw] with j hj
    rw [show (c j).val • b j = (r j).val.hom (a j) • b j from lift_smul _ _ _]
    exact hj.2
  obtain ⟨q,hq⟩ := plane_near h i l u hx hu r he w
  have hw' := centre_limit h i l u r he hq
  have hb' : Converges (fun j => plane h i (he j) (b j)) L q := by
    have eq (j : I) : plane h i (he j) (b j) = plane h i (he j) (w j) := by
      unfold b
      rw [← lift_smul]
      exact congrArg (fun t => whole h i (he j) (oldPoint _ t))
        ((OrbitSurface.projection_eq_iff _ _ _).mpr ⟨lift (r j) (d j),rfl⟩).symm
    simp_rw [eq]
    exact hw'
  have hq' := short_at_node h i l u hx hu r he b c ht hh q hb'
  have hh' := node_spread h i l u hx hu r he (z := w) (w := z) hq' hw'
    (D := B) (hw.mono fun j hj => mem_closedBall.mp hj.1)
  rw [hh'.unique pr hc] at hq'
  exact hq' hp

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
