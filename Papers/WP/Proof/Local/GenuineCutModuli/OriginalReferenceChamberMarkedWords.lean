import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberCoordinates
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrderedNativeAmbientCuspWords

/-! The chamber marking reads every physical boundary and cusp generator
as the prescribed primitive word in the original ambient surface. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 610000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.CutTree
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CuspLabels WP.V5.Local.CoreMarking
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl
local notation "E[" c "]" => originalPieceCuspWallOrder D c
local notation "Cs[" c "]" => {j : Fin n // (D).cuspVertex j = c}
local notation "Bs[" c "]" => {j : Fin r × Fin 2 // (D).edgeVertex j = c}
local notation "ce[" c "]" => (Fintype.equivFin (Cs[c])).symm
local notation "be[" c "]" => (Fintype.equivFin (Bs[c])).symm
local notation "Q[" c "]" => orderedNativeMixedCusps R l κ hi hs hd hf β c (ce[c])
local notation "B[" c "]" => orderedNativeMixedBoundary R l κ hi hs hd hf β c (be[c])

variable {S : CofiniteSurfaceGroup}

/-- Both occurrences of an actual self-seam have the proper individual
marked generator, read in the same original ambient deck group. -/
theorem original_reference_marked_chamber_boundary_word (c : Fin (D).components)
    (Q : PeripheralSystem S.val ((D).boundaryCount c))
    (M : CoreMarking S (Γ[c]) (reindexPeripheral Q (E[c])) (Q[c]) (B[c]))
    (s : Bs[c]) :
    pslConjugateOrInverse (nativeReferencePSLAxis R.val l (κ s.val.1)).deck
      (markedChamberDeckEmbedding M (hSub[c])
        (Q.generator ((Fintype.equivFin ((D).Boundary c)) (Sum.inr s)))) := by
  let j := Fintype.equivFin (Bs[c]) s
  have hS : be[c] j = s := (Fintype.equivFin (Bs[c])).symm_apply_apply s
  have hIndex : E[c] (Fin.natAdd (Fintype.card (Cs[c])) j) =
      Fintype.equivFin ((D).Boundary c) (Sum.inr s) := by
    unfold originalPieceCuspWallOrder
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr, hS]
    rfl
  have hNative := original_reference_chamber_ordered_boundary_word R l κ hi hs hd hf β c (be[c]) j
  have hMark := pslConjugate_inclusion (hSub[c]) (M.boundary_labels j)
  change pslConjugateOrInverse (markedChamberDeckEmbedding M (hSub[c])
    (Q.generator (E[c] (Fin.natAdd (Fintype.card (Cs[c])) j)))) _ at hMark
  rw [hS] at hNative
  rw [← hIndex]
  exact pslConjugate_trans hNative (pslConjugate_symm hMark)

/-- The actual marked cusp generator belongs to the original ambient
parabolic class of its labelled puncture. -/
theorem original_reference_marked_chamber_cusp_word (c : Fin (D).components)
    (Q : PeripheralSystem S.val ((D).boundaryCount c))
    (M : CoreMarking S (Γ[c]) (reindexPeripheral Q (E[c])) (Q[c]) (B[c]))
    (s : Cs[c]) :
    pslConjugateOrInverse (P₀.generator s.val)
      (markedChamberDeckEmbedding M (hSub[c])
        (Q.generator ((Fintype.equivFin ((D).Boundary c)) (Sum.inl s)))) := by
  let j := Fintype.equivFin (Cs[c]) s
  have hS : ce[c] j = s := (Fintype.equivFin (Cs[c])).symm_apply_apply s
  have hIndex : E[c] (Fin.castAdd (Fintype.card (Bs[c])) j) =
      Fintype.equivFin ((D).Boundary c) (Sum.inl s) := by
    unfold originalPieceCuspWallOrder
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl, hS]
    rfl
  have hNative := ordered_native_mixed_cusp_ambient_signed_word R l P₀ κ hi hs hd hf c (ce[c]) j
  have hMark := pslConjugate_inclusion (hSub[c]) (M.cusp_labels j)
  change pslConjugateOrInverse (markedChamberDeckEmbedding M (hSub[c])
    (Q.generator (E[c] (Fin.castAdd (Fintype.card (Bs[c])) j)))) _ at hMark
  rw [hS] at hNative
  rw [← hIndex]
  exact pslConjugate_trans hNative (pslConjugate_symm hMark)

/-- The same physical boundary word in any labelled presentation of its
original child chamber. -/
theorem original_reference_marked_chamber_boundary_word_reindex (c : Fin (D).components)
    {m : ℕ} (e : Fin ((D).boundaryCount c) ≃ Fin m)
    (Q : PeripheralSystem S.val m)
    (M : CoreMarking S (Γ[c]) (reindexPeripheral Q ((E[c]).trans e)) (Q[c]) (B[c]))
    (s : Bs[c]) :
    pslConjugateOrInverse (nativeReferencePSLAxis R.val l (κ s.val.1)).deck
      (markedChamberDeckEmbedding M (hSub[c])
        (Q.generator (e ((Fintype.equivFin ((D).Boundary c)) (Sum.inr s))))) :=
  original_reference_marked_chamber_boundary_word R l κ hi hs hd hf P₀ c
    (reindexPeripheral Q e) M s

/-- The same physical cusp word in any labelled presentation of its
original child chamber. -/
theorem original_reference_marked_chamber_cusp_word_reindex (c : Fin (D).components)
    {m : ℕ} (e : Fin ((D).boundaryCount c) ≃ Fin m)
    (Q : PeripheralSystem S.val m)
    (M : CoreMarking S (Γ[c]) (reindexPeripheral Q ((E[c]).trans e)) (Q[c]) (B[c]))
    (s : Cs[c]) :
    pslConjugateOrInverse (P₀.generator s.val)
      (markedChamberDeckEmbedding M (hSub[c])
        (Q.generator (e ((Fintype.equivFin ((D).Boundary c)) (Sum.inl s))))) :=
  original_reference_marked_chamber_cusp_word R l κ hi hs hd hf P₀ c
    (reindexPeripheral Q e) M s

end WP.V5.GenuineChildCut
