import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalLabel

/-! A genuine equivariant reversal for an arbitrary prescribed full reference pants system. -/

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


include l in
theorem reversal_reference :
    ∃ (G : ℍ ≃ₜ ℍ) (e : MulAut (Deck R.val)), IsotopicToIdentity (G.trans vertical) ∧
      (∀ b : Deck R.val, ∀ y : ℍ, G ((b : PSL2) • y) = (e b : PSL2) • G y) ∧
      (∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i))) ∧
      ∀ i : I₀, ∃ (b : Word) (r : ℝ), ∀ t,
        G ((D.axis i).axis t) = (b : PSL2) • (D.axis i).axis (r - t) := by
  let ha : IsSimpleCut R.val D.axis := ⟨D.simple,D.disjoint⟩
  let κ := prescribedNativeTuple R.val l D.axis
  let hκ := prescribedNativeTuple_simple_disjoint R.val l D.axis ha
  let hf := actual_reference_native_finite_area R l
  let C := cutData Δ κ hκ.1 hκ.2.1 hκ.2.2 hf β
  have hV (c : Fin C.components) :
      Nonempty (ReverseVertex Δ κ hκ.1 hκ.2.1 hκ.2.2 hf β c) := by
    obtain ⟨_,_,⟨Q⟩⟩ := labelled_full_reference R P D l D.axis ha β c
    exact reversed_vertex Δ κ hκ.1 hκ.2.1 hκ.2.2 hf β c Q
  let r₀ := fun c => Classical.choice (hV c)
  obtain ⟨G,M,hO,hp,he⟩ := reversal_plane Δ κ hκ.1 hκ.2.1 hκ.2.2 hf β r₀
  refine ⟨G,(E).symm.trans (M.trans E),hO,reversal_action l M G he,?_,?_⟩
  · exact fun i => reversal_label l M i (reversal_cusp Δ κ hκ.1 hκ.2.1 hκ.2.2 hf β r₀ G M hp he i)
  · intro i
    let p := nativePrimitiveAxis R.val l (D.axis i)
    let q := Classes.representative Δ (κ i)
    have hq : Classes.classOf Δ p = Classes.classOf Δ q :=
      (Classes.class_representative Δ (κ i)).symm
    have hA (t : ℝ) : π (G (q.axis t)) = π (q.axis (-t)) :=
      (hp _).trans (reversal_axes Δ κ hκ.1 hκ.2.1 hκ.2.2 hf β r₀ i t)
    have hP (d : Δ) (y : ℍ) : π (G (d • y)) = π (G y) := by
      rw [he,OrbitSurface.projection_smul]
    obtain ⟨δ,r,hδ⟩ := reversal_parameters Δ p q hq G hP hA
    exact ⟨E δ,r,fun t => (hδ t).trans (lift_action R.val l δ _).symm⟩

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
