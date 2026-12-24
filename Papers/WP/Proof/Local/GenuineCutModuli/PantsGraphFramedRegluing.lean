import Papers.WP.Proof.Local.GenuineCutModuli.PantsGraphPathNormalization
import Papers.WP.Proof.Local.GenuineCutModuli.PantsGraphAMoveTransport

/-! A normalized tree compares two original pants diagrams after the
individual artificial leaves have been paired and reglued by their original labels. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

open Set Function
open scoped BigOperators

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.RandomGeometry.PlanarCut

variable {n r : ℕ}

local notation "Outside[" ℓ "]" => {e : Fin r // e ∉ range (ℓ)}

/-- The complement of any chosen labelled spanning tree has the original genus
as its exact finite cardinality. -/
theorem pantsOpening_complement_card  (D : MulticurveCutData n r) {g : ℕ}
    (T : SimpleGraph (Fin D.components)) (ℓ : T.edgeSet → Fin r)
    (hT : T.IsTree) (hName : ∀ e, edgePair D (ℓ e) = e.val)
    (hGenus : ∀ c, D.genus c = 0) (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    Nat.card (Outside[ℓ]) = g := by
  have h := pantsTreeCut_leafCount D T ℓ hT hName hGenus hEuler
  change Nat.card (Fin n ⊕ (Outside[ℓ] × Fin 2)) = n + 2 * g at h
  rw [Nat.card_sum,Nat.card_prod,Nat.card_fin,Nat.card_fin] at h
  omega

private def openingEdgeSplit (D : MulticurveCutData n r)
    (T : SimpleGraph (Fin D.components)) (ℓ : T.edgeSet → Fin r) (hℓ : Injective ℓ) :
    T.edgeSet ⊕ Outside[ℓ] ≃ Fin r := by
  classical
  exact ((Equiv.ofInjective ℓ hℓ).sumCongr (Equiv.refl (Outside[ℓ]))).trans
    (Equiv.sumCompl (range ℓ))

private theorem openingEdgeSplit_inl (D : MulticurveCutData n r)
    (T : SimpleGraph (Fin D.components)) (ℓ : T.edgeSet → Fin r) (hℓ : Injective ℓ)
    (e : T.edgeSet) : openingEdgeSplit D T ℓ hℓ (.inl e) = ℓ e := rfl

private theorem openingEdgeSplit_inr (D : MulticurveCutData n r)
    (T : SimpleGraph (Fin D.components)) (ℓ : T.edgeSet → Fin r) (hℓ : Injective ℓ)
    (e : Outside[ℓ]) : openingEdgeSplit D T ℓ hℓ (.inr e) = e.val := rfl

private def signedHalfEdges {a b : ℕ} (e : Fin a ≃ Fin b) (flip : Fin a → Bool) :
    HalfEdge a ≃ HalfEdge b where
  toFun x := (e x.1, if flip x.1 then x.2.rev else x.2)
  invFun x := (e.symm x.1, if flip (e.symm x.1) then x.2.rev else x.2)
  left_inv := by
    rintro ⟨i,j⟩
    simp only [Equiv.symm_apply_apply]
    cases flip i <;> simp
  right_inv := by
    rintro ⟨i,j⟩
    simp only [Equiv.apply_symm_apply]
    cases flip (e.symm i) <;> simp

private theorem signedHalfEdges_opposite {a b : ℕ} (e : Fin a ≃ Fin b) (flip : Fin a → Bool)
    (i : HalfEdge a) :
    signedHalfEdges e flip (i.1,i.2.rev) =
      ((signedHalfEdges e flip i).1,(signedHalfEdges e flip i).2.rev) := by
  rcases i with ⟨i,j⟩
  cases h : flip i <;> simp [signedHalfEdges,h]

section OriginalOpenings

variable (D E : MulticurveCutData n r)
    (T : SimpleGraph (Fin D.components)) (U : SimpleGraph (Fin E.components))
    (ℓ : T.edgeSet → Fin r) (m : U.edgeSet → Fin r)
    (hℓ : Injective ℓ) (hm : Injective m)

local instance treeEdge₀ : Fintype T.edgeSet := Fintype.ofFinite _
local instance treeEdge₁ : Fintype U.edgeSet := Fintype.ofFinite _

local notation "L₀" => PantsTreeCutLeaves D T ℓ
local notation "L₁" => PantsTreeCutLeaves E U m
local notation "l₀" => Fintype.card (L₀)
local notation "l₁" => Fintype.card (L₁)
local notation "r₀" => Fintype.card T.edgeSet
local notation "r₁" => Fintype.card U.edgeSet
local notation "S₀" => pantsTreeCutSlotEquiv D T ℓ hℓ
local notation "S₁" => pantsTreeCutSlotEquiv E U m hm

/-- A paired-leaf comparison keeps the original cusp labels and matches both
individual artificial sides of each complementary cuff. -/
def pantsOpeningLeafEquiv (outside : Outside[ℓ] ≃ Outside[m]) : Fin l₀ ≃ Fin l₁ :=
  ((Fintype.equivFin (L₀)).symm.trans
    ((Equiv.refl (Fin n)).sumCongr (outside.prodCongr (Equiv.refl (Fin 2))))).trans
      (Fintype.equivFin (L₁))

private def openingWholeEdgeEquiv (outside : Outside[ℓ] ≃ Outside[m])
    (tree : Fin r₀ ≃ Fin r₁) : Fin r ≃ Fin r :=
  (openingEdgeSplit D T ℓ hℓ).symm.trans
    ((((Fintype.equivFin T.edgeSet).trans (tree.trans (Fintype.equivFin U.edgeSet).symm)).sumCongr
      outside).trans (openingEdgeSplit E U m hm))

private def openingWholeFlip (treeFlip : Fin r₀ → Bool) (i : Fin r) : Bool :=
  match (openingEdgeSplit D T ℓ hℓ).symm i with
  | .inl e => treeFlip ((Fintype.equivFin T.edgeSet) e)
  | .inr _ => false

/-- The open slot correspondence reglued through both original labellings. -/
def pantsOpeningWholeSlotEquiv
    (outside : Outside[ℓ] ≃ Outside[m]) (tree : Fin r₀ ≃ Fin r₁)
    (treeFlip : Fin r₀ → Bool) : Slot n r ≃ Slot n r :=
  (S₀).symm.trans
    (((pantsOpeningLeafEquiv D E T U ℓ m outside).sumCongr (signedHalfEdges tree treeFlip)).trans (S₁))

theorem pantsOpeningWholeSlotEquiv_cusp
    (outside : Outside[ℓ] ≃ Outside[m]) (tree : Fin r₀ ≃ Fin r₁)
    (treeFlip : Fin r₀ → Bool) (j : Fin n) :
    pantsOpeningWholeSlotEquiv D E T U ℓ m hℓ hm outside tree treeFlip (.inl j) = .inl j := by
  let i := (Fintype.equivFin (L₀)) (.inl j)
  have hS : (S₀) (.inl i) = .inl j := by
    change (match (Fintype.equivFin (L₀)).symm i with
      | .inl j => Sum.inl j
      | .inr e => Sum.inr (e.1.val,e.2)) = _
    rw [Equiv.symm_apply_apply]
  have hInv : (S₀).symm (.inl j) = .inl i := by rw [← hS,Equiv.symm_apply_apply]
  rw [pantsOpeningWholeSlotEquiv,Equiv.trans_apply,hInv]
  change (S₁) (.inl (pantsOpeningLeafEquiv D E T U ℓ m outside i)) = _
  have hLeaf : pantsOpeningLeafEquiv D E T U ℓ m outside i = (Fintype.equivFin (L₁)) (.inl j) := by
    simp [pantsOpeningLeafEquiv,i]
  rw [hLeaf]
  change (match (Fintype.equivFin (L₁)).symm ((Fintype.equivFin (L₁)) (.inl j)) with
    | .inl j => Sum.inl j
    | .inr e => Sum.inr (e.1.val,e.2)) = _
  rw [Equiv.symm_apply_apply]

theorem pantsOpeningWholeSlotEquiv_side
    (outside : Outside[ℓ] ≃ Outside[m]) (tree : Fin r₀ ≃ Fin r₁)
    (treeFlip : Fin r₀ → Bool) (j : HalfEdge r) :
    pantsOpeningWholeSlotEquiv D E T U ℓ m hℓ hm outside tree treeFlip (.inr j) =
      .inr (signedHalfEdges (openingWholeEdgeEquiv D E T U ℓ m hℓ hm outside tree)
        (openingWholeFlip D T ℓ hℓ treeFlip) j) := by
  obtain ⟨j,k⟩ := j
  obtain ⟨x,rfl⟩ := (openingEdgeSplit D T ℓ hℓ).surjective j
  rcases x with x | x
  · let i := (Fintype.equivFin T.edgeSet) x
    let y := (openingEdgeSplit D T ℓ hℓ) (.inl x)
    have hS : (S₀) (.inr (i,k)) = .inr (y,k) := by
      change Sum.inr (ℓ ((Fintype.equivFin T.edgeSet).symm i),k) = _
      simp only [i,y,Equiv.symm_apply_apply,openingEdgeSplit_inl]
    have hInv : (S₀).symm (.inr (y,k)) = .inr (i,k) := by rw [← hS,Equiv.symm_apply_apply]
    rw [pantsOpeningWholeSlotEquiv,Equiv.trans_apply,hInv]
    have hEdge : openingWholeEdgeEquiv D E T U ℓ m hℓ hm outside tree y =
        m ((Fintype.equivFin U.edgeSet).symm (tree i)) := by
      simp only [openingWholeEdgeEquiv,Equiv.trans_apply,y,Equiv.symm_apply_apply]
      exact openingEdgeSplit_inl E U m hm _
    have hFlip : openingWholeFlip D T ℓ hℓ treeFlip y = treeFlip i := by
      simp only [openingWholeFlip,y,i,Equiv.symm_apply_apply]
    change Sum.inr (m ((Fintype.equivFin U.edgeSet).symm (tree i)),
      if treeFlip i then k.rev else k) =
      Sum.inr (openingWholeEdgeEquiv D E T U ℓ m hℓ hm outside tree y,
        if openingWholeFlip D T ℓ hℓ treeFlip y then k.rev else k)
    rw [hEdge,hFlip]
  · let i := (Fintype.equivFin (L₀)) (.inr (x,k))
    let y := (openingEdgeSplit D T ℓ hℓ) (.inr x)
    have hS : (S₀) (.inl i) = .inr (y,k) := by
      change (match (Fintype.equivFin (L₀)).symm i with
        | .inl j => Sum.inl j
        | .inr e => Sum.inr (e.1.val,e.2)) = _
      simp only [i,y,Equiv.symm_apply_apply,openingEdgeSplit_inr]
    have hInv : (S₀).symm (.inr (y,k)) = .inl i := by rw [← hS,Equiv.symm_apply_apply]
    rw [pantsOpeningWholeSlotEquiv,Equiv.trans_apply,hInv]
    change (S₁) (.inl (pantsOpeningLeafEquiv D E T U ℓ m outside i)) = _
    have hLeaf : pantsOpeningLeafEquiv D E T U ℓ m outside i =
        (Fintype.equivFin (L₁)) (.inr (outside x,k)) := by
      simp [pantsOpeningLeafEquiv,i]
    rw [hLeaf]
    change (match (Fintype.equivFin (L₁)).symm ((Fintype.equivFin (L₁)) (.inr (outside x,k))) with
      | .inl j => Sum.inl j
      | .inr e => Sum.inr (e.1.val,e.2)) = _
    rw [Equiv.symm_apply_apply]
    have hEdge : openingWholeEdgeEquiv D E T U ℓ m hℓ hm outside tree y = (outside x).val := by
      simp only [openingWholeEdgeEquiv,Equiv.trans_apply,y,Equiv.symm_apply_apply]
      exact openingEdgeSplit_inr E U m hm _
    have hFlip : openingWholeFlip D T ℓ hℓ treeFlip y = false := by
      simp only [openingWholeFlip,y,Equiv.symm_apply_apply]
    change Sum.inr ((outside x).val,k) =
      Sum.inr (openingWholeEdgeEquiv D E T U ℓ m hℓ hm outside tree y,
        if openingWholeFlip D T ℓ hℓ treeFlip y then k.rev else k)
    rw [hEdge,hFlip]
    rfl

/-- A fixed graph isomorphism of normalized opened trees yields a framed
original diagram isomorphism after aligning and regluing the named leaves. -/
theorem exists_framed_reglue_comparison
    (A : OpenedPantsTree l₀ r₀ D.components) (B : OpenedPantsTree l₁ r₁ E.components)
    (outside : Outside[ℓ] ≃ Outside[m])
    (v : graph (pantsCutOfIncidence A.incidence) ≃g graph (pantsCutOfIncidence B.incidence)) :
    ∃ (σ : Equiv.Perm (Fin l₀)) (tree : Fin r₀ ≃ Fin r₁) (treeFlip : Fin r₀ → Bool),
      Relation.ReflTransGen cuspSlide A.incidence (relabelCuspSlots A.incidence σ) ∧
      ∀ x : Slot n r,
        v (regluePantsTreeIncidence D T ℓ hℓ (relabelCuspSlots A.incidence σ) x) =
          regluePantsTreeIncidence E U m hm B.incidence
            (pantsOpeningWholeSlotEquiv D E T U ℓ m hℓ hm outside tree treeFlip x) := by
  let leaf := pantsOpeningLeafEquiv D E T U ℓ m outside
  obtain ⟨σ,tree,treeFlip,hChain,hLeaf,hSide⟩ :=
    exists_opened_pants_tree_framed_path_match A B leaf v
  refine ⟨σ,tree,treeFlip,hChain,?_⟩
  intro x
  unfold regluePantsTreeIncidence pantsOpeningWholeSlotEquiv
  simp only [Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases (S₀).symm x with i | ⟨i,j⟩
  · exact hLeaf i
  · exact hSide i j

end OriginalOpenings


/-- Two connected trivalent original diagrams of the same genus with the
same labelled cusps differ by finitely many actual A-moves, followed by a
vertex equivalence and paired signs on the individually numbered cuffs. -/
theorem exists_original_pants_graph_amoves_to_framed_descriptor
    (D E : MulticurveCutData n r) {g : ℕ}
    (hD : D.ConnectedWithin Finset.univ) (hE : E.ConnectedWithin Finset.univ)
    (hDPants : ∀ c, D.genus c = 0 ∧ D.boundaryCount c = 3)
    (hEPants : ∀ c, E.genus c = 0 ∧ E.boundaryCount c = 3)
    (hDEuler : (∑ c, D.genus c) + r + 1 = g + D.components)
    (hEEuler : (∑ c, E.genus c) + r + 1 = g + E.components) :
    ∃ (v : Fin E.components ≃ Fin D.components)
      (Φ : Slot n r ≃ Slot n r) (name : Fin r ≃ Fin r) (flip : Fin r → Bool),
      (∀ i : Fin n, Φ (.inl i) = .inl i) ∧
      (∀ (i : Fin r) (j : Fin 2), Φ (.inr (i,j)) = .inr (name i,if flip i then j.rev else j)) ∧
      Relation.ReflTransGen pantsGraphAMove
        (multicurveIncidence D) (v ∘ multicurveIncidence E ∘ Φ) := by
  classical
  obtain ⟨T,ℓ,hT,hℓ⟩ := exists_original_labelled_spanning_tree D hD
  obtain ⟨U,m,hU,hm⟩ := exists_original_labelled_spanning_tree E hE
  let : Fintype T.edgeSet := Fintype.ofFinite _
  let : Fintype U.edgeSet := Fintype.ofFinite _
  let : Fintype (Outside[ℓ]) := Fintype.ofFinite _
  let : Fintype (Outside[m]) := Fintype.ofFinite _
  let hInjectD := selected_label_injective D T ℓ hℓ
  let hInjectE := selected_label_injective E U m hm
  have hCardD := pantsOpening_complement_card D T ℓ hT hℓ (fun c => (hDPants c).1) hDEuler
  have hCardE := pantsOpening_complement_card E U m hU hm (fun c => (hEPants c).1) hEEuler
  let outside : Outside[ℓ] ≃ Outside[m] := Fintype.equivOfCardEq
    (by simpa only [Nat.card_eq_fintype_card] using hCardD.trans hCardE.symm)
  have hVertices : D.components = E.components := by
    have hZeroD : (∑ c, D.genus c) = 0 := by simp [fun c => (hDPants c).1]
    have hZeroE : (∑ c, E.genus c) = 0 := by simp [fun c => (hEPants c).1]
    rw [hZeroD] at hDEuler
    rw [hZeroE] at hEEuler
    omega
  obtain ⟨A,hChainD,⟨vD⟩⟩ := exists_original_pants_graph_path_normalization D T ℓ hT hℓ
    (fun c => (hDPants c).2)
  obtain ⟨B,hChainE,⟨vE⟩⟩ := exists_original_pants_graph_path_normalization E U m hU hm
    (fun c => (hEPants c).2)
  let vE' : SimpleGraph.pathGraph D.components ≃g graph (pantsCutOfIncidence B.incidence) :=
    Eq.rec (motive := fun k _ => SimpleGraph.pathGraph k ≃g graph (pantsCutOfIncidence B.incidence))
      vE hVertices.symm
  let v := vD.symm.trans vE'
  obtain ⟨σ,tree,treeFlip,hAlign,hReGlue⟩ :=
    exists_framed_reglue_comparison D E T U ℓ m hInjectD hInjectE A B outside v
  let Φ := pantsOpeningWholeSlotEquiv D E T U ℓ m hInjectD hInjectE outside tree treeFlip
  let e := openingWholeEdgeEquiv D E T U ℓ m hInjectD hInjectE outside tree
  let q := openingWholeFlip D T ℓ hInjectD treeFlip
  let F := signedHalfEdges e q
  have hF (j : HalfEdge r) : Φ (.inr j) = .inr (F j) :=
    pantsOpeningWholeSlotEquiv_side D E T U ℓ m hInjectD hInjectE outside tree treeFlip j
  have hBack (j : HalfEdge r) : Φ.symm (.inr j) = .inr (F.symm j) := by
    apply Φ.injective
    rw [Φ.apply_symm_apply,hF,F.apply_symm_apply]
  have hOpp (j : HalfEdge r) :
      F.symm (j.1,j.2.rev) = ((F.symm j).1,(F.symm j).2.rev) := by
    apply F.injective
    rw [F.apply_symm_apply]
    have h := signedHalfEdges_opposite e q (F.symm j)
    change F ((F.symm j).1,(F.symm j).2.rev) = ((F (F.symm j)).1,(F (F.symm j)).2.rev) at h
    rw [F.apply_symm_apply] at h
    exact h.symm
  have hMiddle := regluePantsTreeIncidence_cuspSlides D T ℓ hInjectD hAlign
  have hFinal := pantsGraphAMoves_transport v.toEquiv.symm Φ.symm F.symm hBack hOpp
    (pantsGraphAMoves_reverse hChainE)
  have hEq : regluePantsTreeIncidence D T ℓ hInjectD (relabelCuspSlots A.incidence σ) =
      v.toEquiv.symm ∘ regluePantsTreeIncidence E U m hInjectE B.incidence ∘ Φ := by
    funext x
    apply v.toEquiv.injective
    rw [Function.comp_apply,Function.comp_apply,v.toEquiv.apply_symm_apply]
    exact hReGlue x
  refine ⟨v.toEquiv.symm,Φ,e,q,?_ ,fun i j => hF (i,j),?_⟩
  · exact pantsOpeningWholeSlotEquiv_cusp D E T U ℓ m hInjectD hInjectE outside tree treeFlip
  · rw [hEq] at hMiddle
    exact hChainD.trans (hMiddle.trans hFinal)

end WP.V5.BoundaryRelabelProposal
