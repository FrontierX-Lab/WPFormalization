import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalParameters
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFlipRealization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanNativeReference

/-! Passage to the reference Deck group with the literal peripheral labelling. -/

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


theorem reversal_label (M : Δ ≃* Δ) (i : Fin n)
    (h : ∃ ξ : Δ, M (positiveCuspPrimitive Δ (β i)) = ξ * (positiveCuspPrimitive Δ (β i))⁻¹ * ξ⁻¹) :
    IsConj (P.generator i)⁻¹ ((E).symm.trans (M.trans E) (P.generator i)) := by
  let p := peripheralPrimitive R.val l P i
  let q := cuspClassPrimitive Δ (β i)
  let qPlus := positiveCuspPrimitive Δ (β i)
  have hRel : Quotient.mk (parabolicCuspSetoid Δ) p = Quotient.mk (parabolicCuspSetoid Δ) q :=
    (Quotient.out_eq (β i)).symm
  have hRep : ∃ d : Δ, qPlus = d*q.val*d⁻¹ ∨ qPlus = d*q.val⁻¹*d⁻¹ := by
    refine ⟨1,?_⟩
    by_cases hp : 0 < cuspClassShift Δ (β i)
    · exact Or.inl (by simp [qPlus,positiveCuspPrimitive,positiveParabolicGenerator,q,hp])
    · exact Or.inr (by simp [qPlus,positiveCuspPrimitive,positiveParabolicGenerator,q,hp])
  have hQ := conjugacy_reversal_independent_of_representative M q.val qPlus true hRep h
  obtain ⟨d,hd⟩ := conjugacy_reversal_independent_of_representative M p.val q.val true
    ((parabolicCuspClass_eq_iff Δ p q).mp hRel) hQ
  refine isConj_iff.mpr ⟨E d,?_⟩
  change M ((E).symm (P.generator i)) = d * ((E).symm (P.generator i))⁻¹ * d⁻¹ at hd
  change _ = E (M ((E).symm (P.generator i)))
  rw [hd,map_mul,map_mul,map_inv,map_inv,MulEquiv.apply_symm_apply]

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
theorem reversal_action (M : Δ ≃* Δ) (G : ℍ ≃ₜ ℍ)
    (h : ∀ (d : Δ) y, G (d • y) = M d • G y) (a : Word) (y : ℍ) :
    G ((a : PSL2) • y) = ((E).symm.trans (M.trans E) a : PSL2) • G y := by
  let d := (E).symm a
  have hA := lift_action R.val l d y
  have hB := lift_action R.val l (M d) (G y)
  change G ((a : PSL2) • y) = (E (M d) : PSL2) • G y
  rw [hB]
  change G ((a : PSL2) • y) = M d • G y
  rw [← h d]
  apply congrArg G
  rw [show a = E d from ((E).apply_symm_apply a).symm]
  exact hA

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
