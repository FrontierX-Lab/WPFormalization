import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBriefLength

/-! On the short locus the moment infimum is attained and equals half the squared length. -/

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
variable {g n : ℕ} (h : 2 < 2 * g + n)

local notation "h₁" => stable_succ h
local notation "P₀" => actualWPPeripheral g n h
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "β" => Deck (Subtype.val (actualWPReference g (n + 1) h₁))
local notation "β₀" => Deck (Subtype.val (actualWPReference g n h))
local notation "S₁" => (Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl))
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
open Leading.Fixed.Trinion.Walk WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
open ShortExit Physical.Surgery Leading.Fixed.Trinion
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (stable_succ h)) 0)

theorem brief_moment (i j : Fin (n + 1)) (a b : β)
    (ha : pslConjugateOrInverse ((P₁).generator i) a)
    (hb : pslConjugateOrInverse ((P₁).generator j) b)
    (hl : Brief h ρ (b * a)) (hu : physicalLength (ρ.val.hom (b * a)) ≤ 1 / 2) :
    physicalLength (ρ.val.hom (b * a)) ^ 2 / 2 = pairMoment i j (toModuli ρ) := by
  let v := physicalLength (ρ.val.hom (b * a))
  have hp : 0 < v := hl.1
  have hc : v ^ 2 / 2 ≤ 1 := by change v ≤ _ at hu; nlinarith
  apply le_antisymm
  · apply (pairMoment_iff _ _ _ hc).mpr
    intro x y hx hy
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have hq : 0 < physicalLength (ρ.val.hom (y * x)) := by
      refine lt_of_le_of_ne ?_ (Ne.symm hn)
      unfold physicalLength
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨z,rfl⟩
      exact dist_nonneg
    by_contra! he
    have ht : physicalLength (ρ.val.hom (y * x)) < v := by nlinarith
    exact ht.ne (brief_same_length h ρ i j a b x y ha hb hx hy hl ⟨hq,ht.le.trans hl.2⟩)
  have ht := pairMoment_bounds i j (toModuli ρ)
  exact ((pairMoment_iff i j ρ ht.2).mp le_rfl a b ha hb).resolve_left hp.ne'

theorem short_moment (i j : Fin (n + 1)) {R : ℝ} (hr : 0 < R)
    (hr' : R ≤ 1 / 2) (hm : R ≤ bound)
    (hc : pairMoment i j (toModuli ρ) < R ^ 2 / 2) :
    ∃ a b : β, pslConjugateOrInverse ((P₁).generator i) a ∧
      pslConjugateOrInverse ((P₁).generator j) b ∧
      physicalLength (ρ.val.hom (b * a)) ∈ Ioo 0 R ∧
      physicalLength (ρ.val.hom (b * a)) ^ 2 / 2 = pairMoment i j (toModuli ρ) := by
  obtain ⟨a,b,ha,hb,hn,hu⟩ := (pairMoment_lt i j ρ
    (show R ^ 2 / 2 ≤ 1 by nlinarith)).mp hc
  have hp : 0 < physicalLength (ρ.val.hom (b * a)) := by
    refine lt_of_le_of_ne ?_ (Ne.symm hn)
    unfold physicalLength
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    exact dist_nonneg
  have ht : physicalLength (ρ.val.hom (b * a)) < R := by nlinarith
  exact ⟨a,b,ha,hb,⟨hp,ht⟩,
    brief_moment h ρ i j a b ha hb ⟨hp,ht.le.trans hm⟩ (ht.le.trans hr')⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
