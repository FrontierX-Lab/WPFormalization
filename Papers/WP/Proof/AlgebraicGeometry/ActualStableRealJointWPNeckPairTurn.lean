import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedWindow

/-! The normalized turn attached to an ordered pair of punctures on marked space. -/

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

def turnRadius : ℝ := min (1/2) bound

theorem turnRadius_pos : 0 < turnRadius := lt_min (by norm_num) bound_pos

def turnWitness (p q : Fin n) (t : ℝ) (x y : X₀) : Prop :=
  ∃ (D : ReferencePants (R₀) (P₀) g) (F : ClassicalFNCoordinates D 0) (i : I₀),
    BasedWaist D i p q ∧ cuff D i x < turnRadius ∧ y = waistTurn F i t x

def pairTurn (p q : Fin n) (t : ℝ) (x : X₀) : X₀ := by
  classical
  exact if hw : ∃ y, turnWitness h p q t x y then hw.choose else x

theorem based_equivariance (hs : 2 < 2 * g + (n - 2)) (x : X₀)
    {D E : ReferencePants (R₀) (P₀) g} (F : ClassicalFNCoordinates D 0)
    (B : ClassicalFNCoordinates E 0) {i j : I₀} {p q : Fin n}
    (hi : BasedWaist D i p q) (hj : BasedWaist E j p q)
    {M : GeometricMarkingGroup (P₀)} (C : BorderedWP.InversePrecompositionAction (P₀) 0 M)
    (b : MappingClass (P₀) M) (hl : cuff D i x < turnRadius)
    (hr : cuff E j (move (P₀) 0 C b x) < turnRadius) (t : ℝ) :
    move (P₀) 0 C b (waistTurn F i t x) = waistTurn B j t (move (P₀) 0 C b x) := by
  cases n with
  | zero => exact Fin.elim0 p
  | succ n =>
    have hh : 2 < 2 * g + n := by omega
    exact (based_turn hh x F B hi hj C b (hl.le.trans (min_le_right _ _))
      (hr.le.trans (min_le_right _ _)) t).2

theorem pairTurn_eq (hs : 2 < 2 * g + (n - 2))
    {D : ReferencePants (R₀) (P₀) g} (F : ClassicalFNCoordinates D 0)
    {i : I₀} {p q : Fin n} (hi : BasedWaist D i p q) (x : X₀)
    (hl : cuff D i x < turnRadius) (t : ℝ) :
    pairTurn h p q t x = waistTurn F i t x := by
  classical
  have hw : ∃ y, turnWitness h p q t x y := ⟨_,D,F,i,hi,hl,rfl⟩
  rw [pairTurn,dite_eq_left hw]
  obtain ⟨E,B,j,hj,hr,he⟩ := hw.choose_spec
  let C := actualBorderedInversePrecompositionAction (P₀) 0 (actualGeometricMarkingGroup (P₀))
  have h1 (y : X₀) : move (P₀) 0 C 1 y = y := C.action.one_smul y
  rw [he]
  simpa only [h1] using based_equivariance h hs x B F hj hi C 1 hr (by rw [h1]; exact hl) t

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
