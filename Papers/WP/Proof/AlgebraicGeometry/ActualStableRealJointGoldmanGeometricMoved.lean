import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricMarkingPantsImage
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanStraightenedTotal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPureTotal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedRecut

/-! The cup pairing is invariant under all oriented geometric markings. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 0}
open WP.V5.Local.MarkedReference
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


variable {g : ℕ} {D E : ReferencePants R P g} {j k : Fin (WP.dimension g 0)}

include hf in
theorem moved_total (e : MulAut (Deck R.val)) (he : GeometricMarkingChange P e)
    (A : Cut D j) (hA : ends A = []) :
    total (fun a b => f (e a) (e b)) A = total f A := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨E,hE⟩ := exists_actual_geometric_marking_pants_image l D e he
  obtain ⟨B,hB⟩ := pure_cut E j
  exact (straightened_total f hf A hA B hB e he (hE j)).trans (pure_total f hf B hB A hA)

end Shore

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

theorem geometric_moved (a : M.geometricAut) (hu : Regular u x)
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) (hl : (ends R).length = n) (v w : V) :
    surfaceFunctional (regular_moved C a hu) R hp w v = surfaceFunctional hu R hp w v := by
  by_cases hn : n = 0
  · subst n
    have hR := List.length_eq_zero_iff.mp hl
    rw [closed_surface _ R hp hR,closed_surface hu R hp hR]
    exact Shore.moved_total _ (cup_closed (velocity_cocycle hu v) (velocity_cocycle hu w))
      a.val.symm ((M.geometric_mem _).mp (a⁻¹).property) R hR
  exact pointed_moved C (Nat.pos_of_ne_zero hn) a hu R hp v w

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
