import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedInheritedCuffPlacement
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutRepresentativeCompatibility

/-! The physical FN chart and the native cut factory name the same
primitive classes, with their original reference deck action. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Local.CoreEndsDictionary
open WP.V5.Stage1.DisjointCarriers WP.V5.Local.WordMinimum
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n g r : ℕ} (P : PeripheralSystem R.val n) (E : ReferencePants R P g)

local notation "Γ" => R.val
local notation "F" => actualReferencePantsCut R l P E

/-- The actual pants factory reads the exact physical chart's ordered
native primitive classes. This also fixes the class order for any subset. -/
theorem original_adapted_prescribed_native_tuple (j : Fin r ↪ Fin (pantsDimension g n)) :
    prescribedNativeTuple Γ l (fun i => E.axis (j i)) = (F).classes ∘ j := by
  funext i
  change Classes.classOf l.group (nativePrimitiveAxis Γ l (E.axis (j i))) = (F).classes (j i)
  rw [(F).class_eq]
  apply (Classes.class_eq_iff l.group _ _).mpr
  refine ⟨1,Or.inl ?_⟩
  simpa only [one_mul,inv_one,mul_one] using
    (show (axisToNative Γ l (E.axis (j i))).deck = (nativePrimitiveAxis Γ l (E.axis (j i))).deck from rfl)

/-- The physical chart and the canonical native representatives retain
the exact same lifted chambers and actual stabilizers. -/
theorem original_adapted_native_cut_chamber_compatibility (j : Fin r ↪ Fin (pantsDimension g n)) :
    let a : Fin r → PSLAxis Γ := fun i => E.axis (j i)
    let b := nativeReferencePSLAxis Γ l ∘ ((F).classes ∘ j)
    ∃ e : Vertex Γ a ≃ Vertex Γ b, ∀ u : Vertex Γ a,
      CutTree.componentRegion Γ a u = CutTree.componentRegion Γ b (e u) ∧
      CutTree.componentStabilizer Γ a u = CutTree.componentStabilizer Γ b (e u) := by
  intro a b
  have hA := prescribedNativeTuple_cutOpen Γ l a
  have hB := prescribedNativeTuple_cutOpen Γ l b
  have hA' : prescribedNativeTuple Γ l a = (F).classes ∘ j := original_adapted_prescribed_native_tuple R l P E j
  have hB' : prescribedNativeTuple Γ l b = (F).classes ∘ j :=
    prescribedNativeTuple_nativeReferencePSLAxis Γ l ((F).classes ∘ j)
  rw [hA'] at hA
  rw [hB'] at hB
  exact exists_original_equal_open_cut_chambers Γ a b (hA.symm.trans hB)

end WP.V5.GenuineChildCut
