import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetRest

/-! Commuting rotations of the active pair and every short complementary waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}


local notation "π₀" => forgetMarking (P₀) 0

theorem simultaneous_turns (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q)
    (x : X₀) (hx : Active h p q x) :
    ∃ (D : ReferencePants (R₀) (P₀) g) (F : ClassicalFNCoordinates D 0) (i : I₀),
      BasedWaist D i p q ∧ cuff D i x < turnRadius ∧
      (∀ w : Outside.curves (P₀) p q, Outside.distance x w.val < 1 / 2 →
        ∃ j : I₀, j ≠ i ∧ Outside.project (D.axis j).deck = w.val ∧
          ∀ y : X₀, cuff D j y = Outside.distance y w.val) ∧
      ∀ y : X₀, cuff D i y < turnRadius → ∀ (j : I₀) (s t : ℝ),
        let z := pairTurn h p q s (waistTurn F j t y)
        z = waistTurn F j t (pairTurn h p q s y) ∧
        (∀ k : I₀, cuff D k z = cuff D k y) ∧
        pairMoment p q ((π₀) z) = pairMoment p q ((π₀) y) ∧
        (π₀) (pairTurn h p q (s+1) (waistTurn F j t y)) = (π₀) z ∧
        (π₀) (pairTurn h p q s (waistTurn F j (t+1) y)) = (π₀) z := by
  obtain ⟨E,l,_,he,hl⟩ := active_frame h hs hp x hx
  obtain ⟨D,i,hi,he',hw⟩ := Outside.full_pants E l he x (hl.trans_le (min_le_left _ _))
  obtain ⟨F⟩ := every_chart h D
  refine ⟨D,F,i,hi,?_,?_,?_⟩
  · rw [← Outside.distance_cuff,he',Outside.distance_cuff]
    exact hl
  · intro w h'
    obtain ⟨j,hj⟩ := hw w h'
    exact ⟨j,fun hji => Outside.different hi w (hji ▸ hj),hj,fun y => by
      rw [← Outside.distance_cuff,hj]⟩
  intro y hy j s t z
  have hc (r : ℝ) : pairTurn h p q s (waistTurn F j r y) = waistTurn F j r (pairTurn h p q s y)
    := by
    rw [pairTurn_eq h hs F hi _ (by rwa [waistTurn_cuff]),pairTurn_eq h hs F hi y hy,
      waistTurn_commute]
  have hm (k : I₀) : cuff D k z = cuff D k y := by
    rw [show z = _ from hc t,waistTurn_cuff,pairTurn_eq h hs F hi y hy,waistTurn_cuff]
  refine ⟨hc t,hm,?_,pairTurn_periodic h hs hp _ s,?_⟩
  · rw [(active_read h hs F hi z ((hm i).trans_lt hy)).1,
      (active_read h hs F hi y hy).1,hm]
  rw [show z = _ from hc t,hc]
  exact waistTurn_periodic F j _ t

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
