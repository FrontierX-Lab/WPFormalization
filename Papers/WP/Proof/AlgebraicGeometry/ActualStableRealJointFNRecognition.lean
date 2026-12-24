import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHitEquiv

/-! Actual geometric labels from the identification of point classes and isotropy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
abbrev Object (g n : ℕ) :=
  StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


variable (a : ℕ) (π : RealModel (WP.dimension g n) → BorderedWP.Moduli P L)
  (α : RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)

local notation "H" => BorderedWP.actualStabilizer P L C (O.centre a)
local notation "B" => Branch (region F O a) (quotient F) π

def Recognizes (w : Pieces.Cutoff (domains hr)) (K : Set V)
    (Y : Object g n) (x : BorderedWP.MarkedClass P L) : Prop :=
  ∀ y : V, complexify _ y ∈ w.support →
    (Nonempty (Y ⟶ (domains hr).curve w.target (complexify _ y)) ↔
      y ∈ K ∧ π y = BorderedWP.forgetMarking P L x)

def arrowTorsor {Y Z : Object g n} (b : Y ⟶ Z) : (Y ⟶ Y) ≃ (Y ⟶ Z) where
  toFun f := f ≫ b
  invFun f := f ≫ Groupoid.inv b
  left_inv _ := by simp
  right_inv _ := by simp

namespace Refinement

variable {F O a π α} {K : Set (RealModel (WP.dimension g n))}
    (R : Refinement F O a π α K)

variable (w : Pieces.Cutoff (domains hr))
  (Y : Object g n) (x : BorderedWP.MarkedClass P L)
  (e : BorderedWP.actualStabilizer P L C x ≃ (Y ⟶ Y))

variable (hK : K ⊆ w.realSupport) (h : Recognizes hr π w K Y x)

include e hK h in
theorem arrows (y : K) :
    Nonempty (Transport C (R.marking y) x ≃
      (Y ⟶ (domains hr).curve w.target (complexify _ y.val))) := by
  have hu : Nonempty (Transport C (R.marking y) x) ↔
      Nonempty (Y ⟶ (domains hr).curve w.target (complexify _ y.val)) := by
    rw [transport_iff, R.marking_projection, h y.val (hK y.property)]
    exact ⟨fun h => ⟨y.property,h⟩,And.right⟩
  by_cases he : Nonempty (Transport C (R.marking y) x)
  · exact ⟨(transportEquiv he.some).trans (e.trans (arrowTorsor (hu.mp he).some))⟩
  let _ := not_nonempty_iff.mp he
  let _ := not_nonempty_iff.mp (mt hu.mpr he)
  exact ⟨Equiv.equivEmpty _ |>.trans (Equiv.equivEmpty _).symm⟩

abbrev Arrivals (K : Set V) :=
  Σ y : K, Y ⟶ (domains hr).curve w.target (complexify _ y.val)

def identify (e : BorderedWP.actualStabilizer P L C x ≃ (Y ⟶ Y))
    (hK : K ⊆ w.realSupport) (h : Recognizes hr π w K Y x) :
    R.Labels x ≃ Arrivals hr w Y K :=
  Equiv.sigmaCongrRight (fun y => (R.arrows hr w Y x e hK h y).some)

end Refinement

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
