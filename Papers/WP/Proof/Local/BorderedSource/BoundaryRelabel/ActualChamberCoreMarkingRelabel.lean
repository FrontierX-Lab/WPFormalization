import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberMixedRestriction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCommonCuffTraceMeasure

/-! Change the selected local reference marking of an actual chamber
while reindexing exactly its old marked peripheral labels. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource WP.V5.ReindexedCut WP.V5.CutComponentFamily
open WP.V5.CuspOpening WP.V5.Local.CuspLabels

variable {R : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n : ℕ}
  {P : PeripheralSystem R.val n} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
  {σ : Equiv.Perm (Fin n)} (e : Fin (a+k) ≃ Fin n)
  (M : CoreMarking R Γ (reindexPeripheral P e) Q B) (r : PeripheralRelabelling P σ)

/-- The actual target cusp and boundary markings are unchanged after
precomposing the actual plane map and correcting the local label order. -/
def original_chamber_marking_precompose_cuff_relabel :
    CoreMarking R Γ (reindexPeripheral P (e.trans σ.symm)) Q B where
  equivalence := r.deck.trans M.equivalence
  plane := r.lift.trans M.plane
  oriented := opening_isotopy_trans r.lift_isotopy M.oriented
  equivariant d z := by
    change M.plane (r.lift ((d : PSL2) • z)) = (M.equivalence (r.deck d) : PSL2) • M.plane (r.lift z)
    rw [r.lift_equivariant]
    exact M.equivariant (r.deck d) (r.lift z)
  cusp_labels j := by
    let i : Fin (a+k) := Fin.castAdd k j
    have h := r.peripheral (σ.symm (e i))
    rw [σ.apply_symm_apply] at h
    exact pslConjugate_trans (pslConjugate_symm (pslConjugateOrInverse_map M.equivalence h)) (M.cusp_labels j)
  boundary_labels j := by
    let i : Fin (a+k) := Fin.natAdd a j
    have h := r.peripheral (σ.symm (e i))
    rw [σ.apply_symm_apply] at h
    exact pslConjugate_trans (pslConjugate_symm (pslConjugateOrInverse_map M.equivalence h)) (M.boundary_labels j)

/-- Precomposition uses the same signed primitive word selected in the
local markings, with no extra ambient conjugator. -/
theorem original_chamber_precomposed_cuff_word (a b : Deck R.val) (s : ℤ)
    (h : r.deck a = b^s) :
    (original_chamber_marking_precompose_cuff_relabel e M r).equivalence a = (M.equivalence b)^s := by
  change M.equivalence (r.deck a) = (M.equivalence b)^s
  rw [h,map_zpow]

#print axioms original_chamber_marking_precompose_cuff_relabel
#print axioms original_chamber_precomposed_cuff_word

end WP.V5.BoundaryRelabelProposal
