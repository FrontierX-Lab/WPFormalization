import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMaximalFineCutPants
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleUnique

/-! Full native cuts have trinion references for every numbering of their cusp classes. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.WPSource

theorem labelled_full_pants
    (R : CofiniteSurfaceGroup) {g n : ℕ} (st : WP.Stable g n)
    (P : PeripheralSystem R.val n) (base : ReferencePants R P g)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin (pantsDimension g n) → PSLAxis R.val) (ha : IsSimpleCut R.val a)
    (β : Fin n ≃ ParabolicCuspClass l.group) :
    let κ := prescribedNativeTuple R.val l a
    let hκ := prescribedNativeTuple_simple_disjoint R.val l a ha
    let hf := actual_reference_native_finite_area R l
    let D := cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf β
    ∀ c, D.genus c = 0 ∧ D.boundaryCount c = 3 := by
  intro κ hκ hf D c
  have hGenus := actual_reference_geometricGenus R l hf P base
  have hEuler := cut_euler l.group κ hκ.1 hκ.2.1 hκ.2.2 hf β
  change (∑ i : Fin D.components, D.genus i) + pantsDimension g n + 1 =
    CompleteFiniteType.geometricGenus l.group hf + D.components at hEuler
  rw [hGenus] at hEuler
  have hStable := native_marked_vertex_stable l.group κ hκ.1 hκ.2.1 hκ.2.2 hf β
  have hDim := pantsDimension_cut_add D st hStable hEuler
  have hSum : (∑ i : Fin D.components, pantsDimension (D.genus i) (D.boundaryCount i)) = 0 := by
    omega
  have hBound := Finset.single_le_sum
    (f := fun i : Fin D.components => pantsDimension (D.genus i) (D.boundaryCount i))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ c)
  rw [hSum] at hBound
  have hC : WP.Stable (D.genus c) (D.boundaryCount c) := hStable c
  unfold pantsDimension at hBound
  unfold WP.Stable at hC
  omega

theorem labelled_full_reference
    (R : CofiniteSurfaceGroup) {g n : ℕ}
    (P : PeripheralSystem R.val n) (base : ReferencePants R P g)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin (pantsDimension g n) → PSLAxis R.val) (ha : IsSimpleCut R.val a)
    (β : Fin n ≃ ParabolicCuspClass l.group) :
    let κ := prescribedNativeTuple R.val l a
    let hκ := prescribedNativeTuple_simple_disjoint R.val l a ha
    let hf := actual_reference_native_finite_area R l
    let D := cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 hf β
    ∀ c : Fin D.components, ∃ (R₀ : CofiniteSurfaceGroup)
      (P₀ : PeripheralSystem R₀.val (D.boundaryCount c)), Nonempty (ReferencePants R₀ P₀ (D.genus
        c)) := by
  intro κ hκ hf D c
  obtain ⟨hg,hn⟩ := labelled_full_pants R base.stable P base l a ha β c
  have hs : 2 < 2 * D.genus c + D.boundaryCount c := by rw [hg,hn]; decide
  exact ⟨actualWPReference _ _ hs,actualWPPeripheral _ _ hs,⟨actualWPPants _ _ hs⟩⟩

end WP.V5.GenuineChildCut
