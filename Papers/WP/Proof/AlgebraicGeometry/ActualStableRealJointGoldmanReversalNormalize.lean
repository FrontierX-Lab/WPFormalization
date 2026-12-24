import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalReference

/-! A deck translation of the common reversal fixes a chosen axis setwise and inverts its word. -/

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


theorem reversal_normalize (a : PSLAxis R.val)
    (G : ℍ ≃ₜ ℍ) (e : MulAut (Deck R.val)) (ho : IsotopicToIdentity (G.trans vertical))
    (he : ∀ b : Deck R.val, ∀ y : ℍ, G ((b : PSL2) • y) = (e b : PSL2) • G y)
    (b : Word) (r : ℝ) (hr : ∀ t, G (a.axis t) = (b : PSL2) • a.axis (r - t)) :
    ∃ (d : Word) (T : ℍ ≃ₜ ℍ), let k := MulAut.conj d * e
      IsotopicToIdentity (T.trans vertical) ∧
      (∀ w : Word, ∀ z : ℍ, T ((w : PSL2) • z) = (k w : PSL2) • T z) ∧
      k a.deck = a.deck⁻¹ ∧ (∀ t, T (a.axis t) = a.axis (r - t)) := by
  let T := G.trans (Homeomorph.smul (α := ℍ) (b⁻¹ : Word).val)
  let k := MulAut.conj b⁻¹ * e
  have hO : IsotopicToIdentity (T.trans vertical) := by
    have hT : T.trans vertical = (G.trans vertical).trans
        (Homeomorph.smul (reflectingPSL (b⁻¹ : Word).val)) :=
      Homeomorph.ext fun y => vertical_action _ (G y)
    rw [hT]
    exact plane_isotopicToIdentity_composition ho (psl_smul_isotopicToIdentity _)
  have hE (w : Word) (z : ℍ) : T ((w : PSL2) • z) = (k w : PSL2) • T z := by
    change (b⁻¹ : Word).val • G ((w : PSL2) • z) =
      (b⁻¹ * (e w) * (b⁻¹)⁻¹ : Word).val • ((b⁻¹ : Word).val • G z)
    rw [he, Subgroup.coe_mul, Subgroup.coe_mul,Subgroup.coe_inv _ (b⁻¹),mul_smul,inv_smul_smul,
      mul_smul]
  have hA (t : ℝ) : T (a.axis t) = a.axis (r - t) := by
    change (b⁻¹ : Word).val • G (a.axis t) = _
    rw [hr,Subgroup.coe_inv,inv_smul_smul]
  refine ⟨b⁻¹,T,hO,hE,?_,hA⟩
  let _ := native_free_of_torsionFree (Deck R.val) R.val.property.2
  apply IsCancelSMul.right_cancel _ _ (a.axis r)
  have h₁ := hE a.deck (a.axis 0)
  rw [a.translates,zero_add,hA,hA,sub_zero] at h₁
  have h₂ := a.translates (r - a.period)
  rw [sub_add_cancel] at h₂
  change (k a.deck : PSL2) • a.axis r = (a.deck⁻¹ : Word).val • a.axis r
  rw [← h₁,Subgroup.coe_inv]
  exact (inv_smul_eq_iff.mpr h₂.symm).symm

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
