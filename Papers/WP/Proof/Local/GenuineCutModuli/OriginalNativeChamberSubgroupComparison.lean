import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberMarkedWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRegluedNativePSLMarking

/-! The subgroup used to reglue the original cut is the literal
complete-child subgroup used to read restricted holonomy. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)

local notation "Γ" => R.val
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
local notation "G" c:max => cutSurface Γ l F (z c)
local notation "m" c:max => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "I" c:max => originalNativeRegluingStabilizer R l P κ hi hs hd hf c
local notation "hSub" c:max => original_finite_cut_deck_inclusion R l F (z c) (G c) (m c) rfl

/-- The actual re-gluing stabilizer map and actual child inclusion read
the same ambient matrix for every child deck word. -/
theorem original_native_regluing_stabilizer_eq_complete_child_inclusion (c : Fin (D).components)
    (d : Deck (G c)) :
    ((I c) ((m c).equivalence.symm d)).val = Subgroup.inclusion (hSub c) d := by
  rw [originalNativeRegluingStabilizer_coe]
  apply Subtype.ext
  change (l.equivalence (Subgroup.inclusion (FiniteCut.pieceGroup_le l.group F (z c))
    ((m c).equivalence.symm d)) : PSL2) = (d : PSL2)
  rw [←l.projects]
  have h := (m c).projects ((m c).equivalence.symm d)
  rw [(m c).equivalence.apply_symm_apply] at h
  exact h

end WP.V5.GenuineChildCut
