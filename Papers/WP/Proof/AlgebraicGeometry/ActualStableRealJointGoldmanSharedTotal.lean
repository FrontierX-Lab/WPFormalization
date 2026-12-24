import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuffTraceTransport
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuffMarkedDirection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedReversal

/-! A shared unoriented geodesic has the same total in either decomposition. -/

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
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
open WP.V5.Local.MarkedReference
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


variable {g : ℕ} {D : ReferencePants R P g} {j : Fin (WP.dimension g n)}

set_option maxHeartbeats 1800000 in
-- The same deck translation transports both ordered shores and the period generator.
include hf in
theorem shared_total {E : ReferencePants R P g} {k : Fin (WP.dimension g n)}
    (A : Cut D j) (hA : ends A = []) (B : Cut E k) (hB : ends B = [])
    (ht : curveTrace (D.axis j) = curveTrace (E.axis k)) :
    total f A = total f B := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨Z,hZ⟩ := axis_family f hf (E.axis k) (E.simple k) l P
  have hp := physical_primitive f (E.axis k) l Z hZ
  have hl := hp (E.sides k).left
  have hr := hp (E.sides k).right
  obtain ⟨d,s,hs,hDeck,hWall⟩ := original_marked_cuff_wall_transport_of_trace R.val l
    (D.axis j) (E.axis k) (D.simple j) (E.simple k) (Homeomorph.refl ℍ) 1
    (fun _ _ => rfl) ht
  let T : ℍ ≃ₜ ℍ := Homeomorph.smul ((d : PSL2)⁻¹)
  let e := MulAut.conj d⁻¹
  have hT : ∀ (a : Word) z, T ((a : PSL2) • z) = (e a : PSL2) • T z := by
    intro a z
    change ((d : PSL2)⁻¹) • ((a : PSL2) • z) =
      ((d⁻¹ * a * (d⁻¹)⁻¹ : Word) : PSL2) • ((d : PSL2)⁻¹ • z)
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_inv,smul_inv_smul]
  have hAxis : T '' axisWall (D.axis j) = axisWall (E.axis k) := by
    rw [show (Homeomorph.refl ℍ) '' axisWall (D.axis j) = axisWall (D.axis j) from
      image_id _] at hWall
    change (fun z : ℍ => (d : PSL2)⁻¹ • z) '' axisWall (D.axis j) = _
    rw [hWall,image_image]
    simp only [inv_smul_smul,image_id']
  have he : e (D.axis j).deck = (E.axis k).deck ^ s := by
    change (D.axis j).deck = _ at hDeck
    simp only [e,MulAut.conj_apply,hDeck,inv_inv]
    group
  obtain ⟨hL,hR⟩ := original_oriented_marking_cuff_side_sign R.val (D.axis j) (E.axis k)
    (D.sides j) (E.sides k) (E.simple k) T e (psl_smul_isotopicToIdentity _) hT hAxis s hs he
  have hinner : total f A = total (fun a b => f (e a) (e b)) A :=
    inner_total f hf 1 A hA d⁻¹
  rw [hinner,closed_value f B hB hl hr]
  rcases hs with rfl|rfl
  · simp only [ite_true,zpow_one] at hL hR he
    rw [closed_value _ A hA (move_region f e T hT (hL.symm ▸ hl))
      (move_region f e T hT (hR.symm ▸ hr))]
    rw [hR,hL,he]
  simp only [show (-1 : ℤ) ≠ 1 by decide,ite_false,zpow_neg_one] at hL hR he
  rw [closed_value _ A hA (move_region f e T hT (hL.symm ▸ hr))
    (move_region f e T hT (hR.symm ▸ hl))]
  rw [hR,hL,he]
  have ht := OnRegion.inverse f hl.1 (E.axis k).deck
    ((E.sides k).edgeLeft (seamWord (E.sides k)).property)
  have ht' := OnRegion.inverse f hr.1 (E.axis k).deck
    ((E.sides k).edgeRight (seamWord (E.sides k)).property)
  linarith only [ht,ht']

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
