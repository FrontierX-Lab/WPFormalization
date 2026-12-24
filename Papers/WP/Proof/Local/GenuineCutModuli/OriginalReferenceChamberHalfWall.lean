import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberWords
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawSideCatalog

/-! Keep the literal lift and the exact signed half-side when reading a
retained boundary word in the original complete child group. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.CutTree
open WP.V5.Local.CoreMarking WP.V5.Local.CuspLabels WP.V5.ReindexedCut
open WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.IntrinsicBoundary
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "v" c:max => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z" c:max => GlobalFactory.lift l.group F (v c)
local notation "hz" c:max => GlobalFactory.lift_mem l.group F (v c)
local notation "Γ" c:max => cutSurface R.val l F (z c)
local notation "m" c:max => orderedNativeMixedLift R l κ hi hs hd hf β c

/-- The chosen original frontier wall has precisely its named signed
incidence, as read from the lift in its actual coarse chamber. -/
theorem original_reference_retained_halfwall_sign (i : Fin r) (j : Fin 2) :
    cutLiftSide l.group (z ((D).edgeVertex (i,j))) (κ i) (OppositeRegluing.sideDeck l.group κ hi hs hd hf β i j) =
      finTwoEquiv j := by
  let c := (D).edgeVertex (i,j)
  let raw := OppositeRegluing.sideRawLift l.group κ hi hs hd hf β i j
  let hS := orderedCut_simple l.group κ hs
  let hD := orderedCut_disjoint l.group κ hd
  let i₀ := OppositeRegluing.sideBoundaryIndex l.group κ hi hs hd hf β i j
  let p := physicalIndex l.group F (z c) (hz c) hf hS hD i₀
  have hRaw : boundaryCutLiftComponent l.group F (z c) raw = p :=
    boundaryComponentLift_spec l.group F hS hD (z c) (hz c) p
  have hLabel := original_lift_half_label l.group κ hi hs hd (v c) raw
  rw [hRaw] at hLabel
  have hNamed : markedSideEquiv l.group κ hi hs hd ⟨v c,p⟩ = (i,j) := by
    exact (halfSideEquiv_forward l.group κ hi hs hd hf β c i₀).symm.trans
      (congrArg Subtype.val ((halfSideEquiv l.group κ hi hs hd hf β c).apply_symm_apply ⟨(i,j),rfl⟩))
  rw [hNamed] at hLabel
  have hSign := congrArg Prod.snd hLabel
  change j = finTwoEquiv.symm (cutLiftSide l.group (z c) raw.val.1.val raw.val.2) at hSign
  rw [show raw.val.1.val = κ i from OppositeRegluing.sideRawLift_class l.group κ hi hs hd hf β i j] at hSign
  change cutLiftSide l.group (z c) (κ i) raw.val.2 = finTwoEquiv j
  simpa only [Equiv.apply_symm_apply] using (congrArg finTwoEquiv hSign).symm

/-- The marked boundary generator is conjugate up to sign *inside the
child* to the primitive of this very half-wall in its original frame. -/
theorem original_reference_chamber_halfwall_word (s : Fin r × Fin 2) {b : ℕ}
    (f : Fin b ≃ {t : Fin r × Fin 2 // (D).edgeVertex t = (D).edgeVertex s})
    (j : Fin b) (hj : f j = ⟨s,rfl⟩) :
    let c := (D).edgeVertex s
    let d := OppositeRegluing.sideDeck l.group κ hi hs hd hf β s.1 s.2
    ∃ p : Deck (Γ c),
      pslConjugateOrInverse p ((orderedNativeMixedBoundary R l κ hi hs hd hf β c f).axis j).deck ∧
      (p : PSL2) = ((l.equivalence d * (nativeReferencePSLAxis R.val l (κ s.1)).deck *
        (l.equivalence d)⁻¹ : Deck R.val) : PSL2) := by
  let c := (D).edgeVertex s
  let d := OppositeRegluing.sideDeck l.group κ hi hs hd hf β s.1 s.2
  let hS := orderedCut_simple l.group κ hs
  let hD := orderedCut_disjoint l.group κ hd
  let hWall := OppositeRegluing.sideLine_frontier l.group κ hi hs hd hf β s.1 s.2
  let hκ := (orderedCutEquiv l.group κ hi s.1).property
  let A := cutLiftPrimitiveAxis l.group F hS hD (z c) (hz c) (κ s.1) hκ d hWall
  let a := WP.V5.Local.CoreSL.axisToPSL (Γ c) (m c) A
  refine ⟨a.deck,ordered_native_mixed_boundary_halfwall R l κ hi hs hd hf β s f j hj,?_⟩
  let y : (m c).group := ⟨cutLiftGenerator l.group (κ s.1) d,
    cutLiftGenerator_mem_pieceGroup l.group F hS hD (z c) (hz c) (κ s.1) hκ d hWall⟩
  have hA : a.deck = (m c).equivalence y := by
    change (m c).equivalence ((deckEquiv (m c).group).symm ((deckEquiv (m c).group) y)) = _
    rw [(deckEquiv (m c).group).symm_apply_apply]
  have hY : ((m c).equivalence y : PSL2) = (l.equivalence (cutLiftGenerator l.group (κ s.1) d) : PSL2) := by
    rw [← (m c).projects,← l.projects]
  rw [hA,hY,cutLiftGenerator,map_mul,map_mul,map_inv]
  rfl

/-- In any prescribed boundary order, the actual stock cusp is carried
to the precise retained half-wall word inside the same original child. -/
theorem original_reference_stock_cusp_to_halfwall {S : CofiniteSurfaceGroup} {b : ℕ}
    (s : Fin r × Fin 2) (P : PeripheralSystem S.val b)
    (e : Fin ((D).boundaryCount ((D).edgeVertex s)) ≃ Fin b)
    (M : let c := (D).edgeVertex s
      let ce := (Fintype.equivFin {j : Fin n // (D).cuspVertex j = c}).symm
      let be := (Fintype.equivFin {j : Fin r × Fin 2 // (D).edgeVertex j = c}).symm
      CoreMarking S (Γ c) (reindexPeripheral P ((originalPieceCuspWallOrder D c).trans e))
        (orderedNativeMixedCusps R l κ hi hs hd hf β c ce)
        (orderedNativeMixedBoundary R l κ hi hs hd hf β c be)) :
    let c := (D).edgeVertex s
    let d := OppositeRegluing.sideDeck l.group κ hi hs hd hf β s.1 s.2
    ∃ p : Deck (Γ c),
      pslConjugateOrInverse (M.equivalence (P.generator
        (e ((Fintype.equivFin ((D).Boundary c)) (Sum.inr ⟨s,rfl⟩))))) p ∧
      (p : PSL2) = ((l.equivalence d * (nativeReferencePSLAxis R.val l (κ s.1)).deck *
        (l.equivalence d)⁻¹ : Deck R.val) : PSL2) := by
  let c := (D).edgeVertex s
  let be := (Fintype.equivFin {j : Fin r × Fin 2 // (D).edgeVertex j = c}).symm
  let j := Fintype.equivFin {j : Fin r × Fin 2 // (D).edgeVertex j = c} ⟨s,rfl⟩
  have hJ : be j = ⟨s,rfl⟩ := Equiv.symm_apply_apply _ _
  obtain ⟨p,hLocal,hFrame⟩ := original_reference_chamber_halfwall_word R l κ hi hs hd hf β s be j hJ
  have hIndex : (originalPieceCuspWallOrder D c) (Fin.natAdd (Fintype.card {j : Fin n // (D).cuspVertex j = c}) j) =
      (Fintype.equivFin ((D).Boundary c)) (Sum.inr ⟨s,rfl⟩) := by
    unfold originalPieceCuspWallOrder
    simp only [Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,Sum.map_inr]
    change (Fintype.equivFin ((D).Boundary c)) (Sum.inr (be j)) = _
    rw [hJ]
  have hMark := M.boundary_labels j
  change pslConjugateOrInverse (M.equivalence (P.generator
    (e ((originalPieceCuspWallOrder D c) (Fin.natAdd _ j))))) _ at hMark
  rw [hIndex] at hMark
  exact ⟨p,pslConjugate_trans hMark (pslConjugate_symm hLocal),hFrame⟩

end WP.V5.GenuineChildCut
