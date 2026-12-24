import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnReal

/-! The active locus is open and admits a single physical model on a neighbourhood. -/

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

open Holonomy

theorem active_model (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) (x : X₀) (hx : Active h p q x) :
    ∃ (D : ReferencePants (R₀) (P₀) g) (F : ClassicalFNCoordinates D 0) (i : I₀),
      BasedWaist D i p q ∧ Continuous (cuff (L := 0) D i) ∧
      ∀ᶠ y in 𝓝 x, Active h p q y ∧ cuff D i y < turnRadius ∧
        pairMoment p q (forgetMarking (P₀) 0 y) = cuff D i y ^ 2 / 2 ∧
        ∀ t, pairTurn h p q t y = waistTurn F i t y := by
  obtain ⟨D,i,⟨F⟩,hi,hl⟩ := active_frame h hs hp x hx
  have hc : Continuous (cuff (L := 0) D i) := by
    rw [show cuff (L := 0) D i = fun z => (F.chart z).val.1 i from
      funext fun z => (chart_length F z i).symm]
    fun_prop
  refine ⟨D,F,i,hi,hc,?_⟩
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hl)] with y hy
  have he := active_read h hs F hi y hy
  exact ⟨he.2,hy,he.1,pairTurn_eq h hs F hi y hy⟩

theorem active_open (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) :
    IsOpen {x | Active h p q x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨_,_,_,_,_,hm⟩ := active_model h hs hp x hx
  exact hm.mono fun _ hy => hy.1

theorem active_continuousAt (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q)
    (x : X₀) (hx : Active h p q x) :
    ContinuousAt (fun y => pairMoment p q (forgetMarking (P₀) 0 y)) x := by
  obtain ⟨D,_,i,_,hc,hm⟩ := active_model h hs hp x hx
  have h' : Continuous (fun y => cuff (L := 0) D i y ^ 2 / 2) :=
    (hc.pow 2).div_const _
  exact h'.continuousAt.congr_of_eventuallyEq (hm.mono fun _ hy => hy.2.2.1)

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
