import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideGate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistMarking
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnPlot

/-! Short turns preserve the gate for every other short primitive class. -/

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

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

open Leading.Fixed.Trinion.Walk
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicThin Axial Axial.Classification
variable {n : ℕ} {R₀ : CofiniteSurfaceGroup} {P : PeripheralSystem R₀.val n}
  (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Y" => BorderedWP.markedImage ρ
local notation "M" => markedReferenceDeckEquiv ρ
local notation "Γ" => linearGroup (Y)


open WP.Geometry.HyperbolicMargulis Axial.PrimitiveRoots FreeLoops

open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.MarkedPantsFamilyProposal
open BorderedWP.TraceCoordinates WP.V5.Local.MarkedReference
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
variable {g : ℕ}
local notation "X₀" => BorderedWP.MarkedRepresentation P 0


open WP.V5.Local.CoreMarking WP.V5.Local.ConformalWitness.ScreenedFiniteCap
namespace Outside

local notation "C₀" => BorderedWP.MarkedClass P 0
local notation "U₀" => BorderedWP.Moduli P 0
variable {i j : Fin n}

open Physical Physical.Surgery
local notation "J₀" => Fin (WP.dimension g n)


local notation "M₀" => actualGeometricMarkingGroup P
local notation "U" => actualBorderedInversePrecompositionAction P 0 M₀
local notation "B₀" => MappingClass P M₀

variable {D : ReferencePants R₀ P g} (F : ClassicalFNCoordinates D 0)
  (hF : ∀ E : ReferencePants R₀ P g, Nonempty (ClassicalFNCoordinates E 0))

include hF in
theorem distance_turn (k : J₀) (x : C₀) (hk : cuff D k x < 1 / 2)
    (w : curves P i j) (hw : distance x w.val < 1 / 2) (t : ℝ) :
    distance (waistTurn F k t x) w.val = distance x w.val := by
  by_cases he : project (D.axis k).deck = w.val
  · rw [← he,distance_cuff,distance_cuff,waistTurn_cuff]
  obtain ⟨d,hd,hp,_,hd'⟩ := w.property
  let f : Bool → D₀ := fun u => if u then d else (D.axis k).deck
  have hi : Function.Injective (fun u => project (f u)) := by
    intro u v hu
    cases u <;> cases v
    · rfl
    · exact (he (hu.trans hd')).elim
    · exact (he (hu.symm.trans hd')).elim
    rfl
  have h₁ : ∀ u, IsAxial (f u : PSL2)
    | false => ⟨_,(D.axis k).isometry,_,(D.axis k).period_pos,(D.axis k).translates⟩
    | true => hd
  have h₂ : ∀ u, ∀ c : D₀, ∀ m : ℕ, 2 ≤ m → c ^ m ≠ f u
    | false => (D.axis k).primitive
    | true => hp
  have h₃ : ∀ u, distance x (project (f u)) < 1 / 2
    | false => (distance_cuff D k x).trans_lt hk
    | true => (congrArg (distance x) hd').trans_lt hw
  obtain ⟨E,I,hI⟩ := include_words D x f h₁ h₂ h₃ hi
  obtain ⟨B⟩ := hF E
  have hv := (waistTurn_word F B (U) (I false) k 1 (hI false).symm t x).2
  have ho (y : C₀) : move P 0 (U) 1 y = y := (U).action.one_smul _
  simp only [inv_one,map_one,ho] at hv
  have hm : project (E.axis (I true)).deck = w.val := (congrArg project (hI true)).trans hd'
  rw [hv,← hm,distance_cuff,distance_cuff,waistTurn_cuff]

include hF in
theorem gate_turn (k : J₀) (x : C₀) (hk : cuff D k x < 1 / 2)
    (i j : Fin n) (t : ℝ) :
    gate D i j (waistTurn F k t x) = gate D i j x := by
  apply finprod_congr
  intro w
  unfold factor
  by_cases hw : distance x w.val < 1 / 2
  · rw [distance_turn F hF k x hk w hw]
  have h' : 1 / 2 ≤ distance (waistTurn F k t x) w.val := by
    by_contra! he
    have hh := distance_turn F hF k (waistTurn F k t x) (by rw [waistTurn_cuff]; exact hk)
      w he (-t)
    rw [← waistTurn_add,add_neg_cancel,waistTurn_zero] at hh
    exact hw (hh.trans_lt he)
  rw [Weak.rise_right (by norm_num : (0:ℝ) < 1 / 8)
      (by linarith : 2 * (1 / 8) ≤ distance (waistTurn F k t x) w.val),
    Weak.rise_right (by norm_num : (0:ℝ) < 1 / 8)
      (by linarith : 2 * (1 / 8) ≤ distance x w.val)]

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
