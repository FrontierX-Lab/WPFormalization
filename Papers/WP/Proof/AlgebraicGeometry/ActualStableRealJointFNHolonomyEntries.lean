import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualMarkedFrickeCompactLifts
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedTwistAdd
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNTwistObservation

/-! Regularity of local matrix lifts and the oriented hyperbolic translation length. -/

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
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def Entries (a : E → SL₂) (x : E) : Prop :=
  ∀ i j, ContDiffAt ℝ 1 (fun z => a z i j) x

namespace Entries
variable {a b : E → SL₂} {x : E}

theorem const (A : SL₂) : Entries (fun _ => A) x := fun _ _ => contDiffAt_const

theorem comp (ha : Entries a x) {u : H → E} {y : H} (hu : ContDiffAt ℝ 1 u y)
    (he : u y = x) : Entries (a ∘ u) y := by
  subst x
  exact fun i j => (ha i j).comp y hu

theorem neg (ha : Entries a x) : Entries (fun z => -a z) x := fun i j => (ha i j).neg

theorem mul (ha : Entries a x) (hb : Entries b x) :
    Entries (fun z => a z * b z) x := by
  intro i j
  change ContDiffAt ℝ 1 (fun z => ((a z).val * (b z).val) i j) x
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((ha i 0).mul (hb 0 j)).add ((ha i 1).mul (hb 1 j))

theorem inv (ha : Entries a x) : Entries (fun z => (a z)⁻¹) x := by
  intro i j
  change ContDiffAt ℝ 1 (fun z => ((a z)⁻¹).val i j) x
  simp only [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact ha 1 1
  · exact (ha 0 1).neg
  · exact (ha 1 0).neg
  · exact ha 0 0

theorem diag {t : E → ℝ} (ht : ContDiffAt ℝ 1 t x) :
    Entries (fun z => axialDiagonal (t z)) x := by
  intro i j
  change ContDiffAt ℝ 1 (fun z => (axialDiagonal (t z)).val i j) x
  simp only [WP.Geometry.HyperbolicCollar.diagonal_val]
  fin_cases i <;> fin_cases j
  · exact (ht.div_const 2).exp
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact (ht.div_const 2).exp.inv (Real.exp_ne_zero _)

theorem trace (ha : Entries a x) :
    ContDiffAt ℝ 1 (fun z => Matrix.trace (a z).val) x := by
  simp only [Matrix.trace_fin_two]
  exact (ha 0 0).add (ha 1 1)

theorem length (ha : Entries a x) (hp : 2 < |Matrix.trace (a x).val|) :
    ContDiffAt ℝ 1 (fun z => traceLength (a z)) x := by
  have he : Matrix.trace (a x).val ≠ 0 := abs_pos.mp (by linarith)
  have ht : ContDiffAt ℝ 1 (fun z => |Matrix.trace (a z).val| / 2) x :=
    (ha.trace.abs (n := 1) he).div_const 2
  have hg : |Matrix.trace (a x).val| / 2 ∈ Ioi (1 : ℝ) := by
    rw [mem_Ioi]
    linarith
  exact (contDiffAt_const (c := (2 : ℝ))).mul ((Real.contDiffAt_arcosh hg).comp
    (f := fun z => |Matrix.trace (a z).val| / 2) x ht)

end Entries

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
