import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalShores
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredSmooth

/-! Simultaneous reversal of every cuff of an arbitrary prescribed reference decomposition. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Reflection

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open RelativeHomeomorphGerm PlanarDiskCollarGerm
open WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource WP.Topology.PlaneIsotopy
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Filling.Developing.Mirror

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.WPSource WP.V5.Local.Joint WP.V5.Local.CutTree WP.V5.Local.WordMinimum
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open MarkedCut OppositeRegluing WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift

variable {n g : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
  (D : ReferencePants R P g) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "β" => peripheralCuspClassEquiv R.val l P
local notation "Word" => Deck R.val
local notation "π" => OrbitSurface.projection Δ
local notation "E" => l.equivalence
local notation "I₀" => Fin (WP.dimension g n)


theorem cuff_reversal :
    ∃ (G : ℍ ≃ₜ ℍ) (e : MulAut (Deck R.val)), IsotopicToIdentity (G.trans vertical) ∧
      (∀ b : Deck R.val, ∀ y : ℍ, G ((b : PSL2) • y) = (e b : PSL2) • G y) ∧
      (∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i))) ∧ CuffReversal D e := by
  let lift₀₀ := classicalLift (Deck R.val) R.val.property.2
  let := classicalLift_discrete (Deck R.val) R.val.property.2
  let := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨G,e,ho,he,hp,ha⟩ := reversal_reference D lift₀₀
  refine ⟨G,e,ho,he,hp,fun j => ?_⟩
  obtain ⟨b,r,hb⟩ := ha j
  obtain ⟨d,T,hT,hk,hd,ht⟩ := reversal_normalize (D.axis j) G e ho he b r hb
  refine ⟨d,T,hk,hd,?_⟩
  exact reversed_shores (D.axis j) (D.sides j) (D.simple j) T (MulAut.conj d * e) hT hk r ht

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
