import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedTest

/-! The normalized trace integral computes the closed cup value for an actual physical cut. -/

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
open Metric Function
open Pieces.Moving Plane Physical.Liouville.Puncture Weighted

variable {R T : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
  (U V : Deck R.val → Mat)
  (m : Deck T.val ≃* Deck R.val)
local notation "Word" => Deck T.val
local notation "pullCup" => fun a b => cup ρ U V (m a) (m b)


variable {a : PSLAxis T.val} (S : CutSides a)
    (ha : InjOn (WP.V5.Local.Representation.projection T.val ∘ a.axis) (Ico 0 a.period))
    {w : ℂ → ℝ} (hw : Weight upper (coverMove S) w)
    (hz : ∀ z ∈ tsupport w, liftPoint S z ∈ zone a)
    (F H : ℂ → Mat)
    (hF : ∀ z ∈ upper, ContDiffAt ℝ ∞ F z)
    (hH : ∀ z ∈ upper, ContDiffAt ℝ ∞ H z)
    (hU : ∀ (b : Deck T.val) z, z ∈ upper →
      F (coverMove S b z) = U (m b) + act (ρ.val.hom (m b)) (F z))
    (hV : ∀ (b : Deck T.val) z, z ∈ upper →
      H (coverMove S b z) = V (m b) + act (ρ.val.hom (m b)) (H z))

set_option maxHeartbeats 1000000 in
-- Identify the two germs, the cyclic return and the chamber representatives of the cut.
include ha hw hz hF hH hU hV in
theorem physical_flux (hu : Cocycle ρ U) (hv : Cocycle ρ V)
    (Z : Set ℍ → Word → ℝ) (hZ : ∀ C, Regional (pullCup) (componentRegion a C) Z) :
    (∫ z, w z * traceWedge (fderiv ℝ F z) (fderiv ℝ H z)) =
      -(Z (componentRegion a S.right) a.deck - Z (componentRegion a S.left) a.deck) := by
  have hc (z : ℂ) (h : z ∈ tsupport w) (hn : z.re ≠ 0) :
      liftPoint S z ∈ cutComplement a :=
    (hz z h).resolve_left (fun h' => hn ((on_axis S (hw.inside h)).mp h'))
  have hm (C : CutComponent a) (d : Word) : Regional (pullCup) (d • componentRegion a C) Z := by
    obtain ⟨B,hB⟩ := move_component_region d C
    rw [hB]
    exact hZ B
  have hs : a.deck ∈ wallStabilizer a := by
    rw [S.edgeCyclic]
    exact Subgroup.mem_zpowers _
  apply trace_stokes ρ U V m (moving S) hw F H hF hH hU hV hu hv (move_hol S)
    (fun _ h => h) line_inside a.deck a.period_pos (line_shift S) _
    _ _ (fun z => componentRegion a (side S (liftPoint S z)))
    (MulAction.mem_stabilizer_iff.mp (S.edgeLeft hs))
    (MulAction.mem_stabilizer_iff.mp (S.edgeRight hs))
    _ _ _ Z (hm _) (hm _) (fun _ _ _ => hm _)
  · intro g t h
    have he := hz _ h
    rw [lift_move,lift_line] at he
    exact zone_stabilizer S g (mem_range_self t) he
  · intro z h hn
    filter_upwards [side_local S (hw.inside h) (hc z h hn)] with y hy using congrArg
      (componentRegion a) hy
  · intro z h hn
    filter_upwards [side_germ S ha (hw.inside h) hn] with y hy
    by_cases h' : 0 < y.re <;> simp [hy,h']
  · intro g z h hn _
    rw [lift_move,side_move S g (hc z h hn)]

variable {g : ℕ} {D : ReferencePants R P g} {j : Fin (WP.dimension g n)}

set_option maxHeartbeats 950000 in
-- Pull the oriented total back to the reference group along the marked homeomorphism.
include ha hw hz hF hH hU hV in
theorem trace_total (hu : Cocycle ρ U) (hv : Cocycle ρ V)
    (A : Cut D j) (hA : ends A = []) (Q : PeripheralSystem T.val 0)
    (ht : a.deck = m.symm (D.axis j).deck)
    (G : ℍ ≃ₜ ℍ) (hG : IsotopicToIdentity G)
    (hE : ∀ (b : Deck R.val) (z : ℍ), G ((b : PSL2) • z) = (m.symm b : PSL2) • G z) :
    (∫ z, w z * traceWedge (fderiv ℝ F z) (fderiv ℝ H z)) = -total (cup ρ U V) A := by
  let l := classicalLift (Deck T.val) T.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck T.val) T.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck T.val) T.val.property.2
  obtain ⟨Z,hZ⟩ := axis_family (pullCup) (pull_closed ρ U V m hu hv) a ha l Q
  have hp := physical_primitive (pullCup) a l Z hZ
  have he := carried_total (pullCup) A hA a S ha m.symm ht G hG hE Z hp
  simp only [MulEquiv.apply_symm_apply] at he
  rw [physical_flux ρ U V m S ha hw hz F H hF hH hU hV hu hv Z hp,he]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
