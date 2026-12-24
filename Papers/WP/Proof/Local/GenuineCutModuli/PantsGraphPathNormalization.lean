import Papers.WP.Proof.Local.GenuineCutModuli.PantsTreeBranchReduction
import Papers.WP.Proof.Local.GenuineCutModuli.FiniteTreePathNormalization

/-! The full original pants incidence reaches an opened path by a finite
chain of original A-moves, with every side of every complementary cuff retained. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 620000

open Set Function

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.RandomGeometry.PlanarCut

variable {n r : ℕ} (D : MulticurveCutData n r)
  (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r)

local instance openedTreeEdgeFintype : Fintype T.edgeSet := Fintype.ofFinite _

local notation "n₀" => Fintype.card (PantsTreeCutLeaves D T label)
local notation "r₀" => Fintype.card T.edgeSet
local notation "TreeCut" => pantsTreeCut D T label
local notation "a" => multicurveIncidence (pantsTreeCut D T label)

private def boundarySlots {m s : ℕ} (C : MulticurveCutData m s) (v : Fin C.components) :
    {q : Slot m s // (multicurveIncidence C) q = v} ≃ C.Boundary v where
  toFun
    | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
    | ⟨.inr e,h⟩ => .inr ⟨e,h⟩
  invFun
    | .inl ⟨i,h⟩ => ⟨.inl i,h⟩
    | .inr ⟨e,h⟩ => ⟨.inr e,h⟩
  left_inv := by rintro ⟨i | e,h⟩ <;> rfl
  right_inv := by rintro (⟨i,h⟩ | ⟨e,h⟩) <;> rfl

theorem selected_label_injective
    (hName : ∀ e, edgePair D (label e) = e.val) : Injective label := by
  intro i j hij
  exact Subtype.ext ((hName i).symm.trans ((congrArg (edgePair D) hij).trans (hName j)))

/-- Every connected original diagram has a spanning tree with each
tree edge given one of its literal original cuff labels. -/
theorem exists_original_labelled_spanning_tree {m s : ℕ} (E : MulticurveCutData m s)
    (hConn : E.ConnectedWithin Finset.univ) :
    ∃ (U : SimpleGraph (Fin E.components)) (name : U.edgeSet → Fin s), U.IsTree ∧
      (∀ e, edgePair E (name e) = e.val) := by
  classical
  obtain ⟨U,hU,hTree⟩ := (graph_connected E hConn).exists_isTree_le
  have hName (e : U.edgeSet) : ∃ j : Fin s, edgePair E j = e.val := by
    rcases e with ⟨e,he⟩
    have hem := SimpleGraph.edgeSet_mono hU he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨_,j,⟨h₀,h₁⟩ | ⟨h₀,h₁⟩⟩ := (graph E).mem_edgeSet.mp hem
      · exact ⟨j,by simp only [edgePair,h₀,h₁]⟩
      · exact ⟨j,by simp only [edgePair,h₀,h₁,Sym2.eq_swap]⟩
  choose name hNames using hName
  exact ⟨U,name,hTree,hNames⟩

/-- The selected spanning tree retains each exact labelled original half-side. -/
def originalOpenedPantsTree (hT : T.IsTree)
    (hName : ∀ e, edgePair D (label e) = e.val)
    (hTri : ∀ v : Fin D.components, D.boundaryCount v = 3) :
    OpenedPantsTree n₀ r₀ D.components := by
  let e := (Fintype.equivFin T.edgeSet).symm
  have hEdge (i : Fin r₀) : edgePair (pantsCutOfIncidence a) i = (e i).val := hName (e i)
  refine ⟨a,?_,?_,?_,?_⟩
  · intro v
    have hCard := (pantsTreeCut_boundaryCount D T label (selected_label_injective D T label hName) v).trans
      (hTri v)
    apply (Nat.card_congr (boundarySlots (TreeCut) v)).trans
    simpa only [MulticurveCutData.boundaryCount, ← Nat.card_eq_fintype_card] using hCard
  · exact (pantsTreeCut_graph D T label hName).symm ▸ hT
  · intro i j hij
    apply e.injective
    exact Subtype.ext ((hEdge i).symm.trans (hij.trans (hEdge j)))
  · intro i h
    have hDiag : (edgePair (pantsCutOfIncidence a) i).IsDiag := by
      change s(a (.inr (i,0)),a (.inr (i,1))).IsDiag
      rw [h]
      simp
    rw [hEdge i] at hDiag
    exact T.not_isDiag_of_mem_edgeSet (e i).property hDiag

/-- A finite original A-move chain realizes the reglued path form of the
selected opening, with an isomorphism of the entire opened graph to a path. -/
theorem exists_original_pants_graph_path_normalization (hT : T.IsTree)
    (hName : ∀ e, edgePair D (label e) = e.val)
    (hTri : ∀ v : Fin D.components, D.boundaryCount v = 3) :
    ∃ U : OpenedPantsTree n₀ r₀ D.components,
      Relation.ReflTransGen pantsGraphAMove (multicurveIncidence D)
        (regluePantsTreeIncidence D T label (selected_label_injective D T label hName) U.incidence) ∧
      Nonempty (SimpleGraph.pathGraph D.components ≃g graph (pantsCutOfIncidence U.incidence)) := by
  let A := originalOpenedPantsTree D T label hT hName hTri
  obtain ⟨U,hChain,hEnd⟩ := exists_opened_pants_tree_without_branches A
  have hMoves := regluePantsTreeIncidence_cuspSlides D T label
    (selected_label_injective D T label hName) hChain
  change Relation.ReflTransGen pantsGraphAMove
    (regluePantsTreeIncidence D T label (selected_label_injective D T label hName) a) _ at hMoves
  rw [reglue_original_pants_tree_incidence] at hMoves
  refine ⟨U,hMoves,?_⟩
  have hIso : Nonempty (SimpleGraph.pathGraph (Fintype.card (Fin D.components)) ≃g
      graph (pantsCutOfIncidence U.incidence)) :=
    exists_graph_iso_pathGraph_of_tree_degree_le_two U.isTree (opened_pants_tree_degree_le_two U hEnd)
  rwa [Fintype.card_fin] at hIso


/-- Two opened labelled pants graphs with the same internal graph can
align all individual leaf labels through finite cusp slides. -/
theorem finite_cusp_slides_match_opened_pants_leaf_labels {m s k m' s' k' : ℕ}
    (U : OpenedPantsTree m s k) (V : OpenedPantsTree m' s' k') (leaf : Fin m ≃ Fin m')
    (e : graph (pantsCutOfIncidence U.incidence) ≃g graph (pantsCutOfIncidence V.incidence)) :
    ∃ σ : Equiv.Perm (Fin m),
      Relation.ReflTransGen cuspSlide U.incidence (relabelCuspSlots U.incidence σ) ∧
      ∀ i : Fin m, e ((relabelCuspSlots U.incidence σ) (.inl i)) = V.incidence (.inl (leaf i)) := by
  classical
  let p (i : Fin m) := U.incidence (.inl i)
  let q (i : Fin m) := e.symm (V.incidence (.inl (leaf i)))
  let GU := graph (pantsCutOfIncidence U.incidence)
  let GV := graph (pantsCutOfIncidence V.incidence)
  let : GU.LocallyFinite := fun _ => Fintype.ofFinite _
  let : GV.LocallyFinite := fun _ => Fintype.ofFinite _
  have hDeg (v : Fin k) : GU.degree v = GV.degree (e v) :=
    (SimpleGraph.Iso.degree_eq e v).symm
  have hCard (v : Fin k) : Nat.card {i : Fin m // q i = v} =
      Nat.card {i : Fin m // p i = v} := by
    let eqFibre : {i : Fin m // q i = v} ≃ {i : Fin m' // V.incidence (.inl i) = e v} :=
      leaf.subtypeEquiv (fun _ => e.symm_apply_eq)
    have hU := pantsIncidence_cusp_card_add_degree U.incidence U.trivalent U.edgeLabels U.noLoops v
    have hV := pantsIncidence_cusp_card_add_degree V.incidence V.trivalent V.edgeLabels V.noLoops (e v)
    change Nat.card {i : Fin m // p i = v} + GU.degree v = 3 at hU
    change Nat.card {i : Fin m' // V.incidence (.inl i) = e v} + GV.degree (e v) = 3 at hV
    rw [Nat.card_congr eqFibre]
    rw [hDeg] at hU
    omega
  let η (v : Fin k) : {i : Fin m // q i = v} ≃ {i : Fin m // p i = v} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hCard v)
  let σ := (Equiv.sigmaFiberEquiv q).symm.trans
    ((Equiv.sigmaCongrRight η).trans (Equiv.sigmaFiberEquiv p))
  let C := pantsCutOfIncidence U.incidence
  have hInc : multicurveIncidence C = U.incidence := by
    funext t
    cases t <;> rfl
  have hTri (v : Fin k) : C.boundaryCount v = 3 := by
    rw [MulticurveCutData.boundaryCount,← Nat.card_eq_fintype_card,← Nat.card_congr (boundarySlots C v)]
    rw [hInc]
    exact U.trivalent v
  have hConn : C.ConnectedWithin Finset.univ := by
    obtain ⟨v⟩ := U.isTree.connected.nonempty
    refine ⟨⟨v,Finset.mem_univ _⟩,fun x _ y _ => ?_⟩
    have hReach := (SimpleGraph.reachable_iff_reflTransGen x y).mp (U.isTree.connected x y)
    exact Relation.ReflTransGen.mono
      (fun _ _ hStep => ⟨Finset.mem_univ _,Finset.mem_univ _,hStep.2⟩) x y hReach
  refine ⟨σ,?_,?_⟩
  · simpa only [hInc] using finite_cusp_slides_realize_boundary_permutation C hConn hTri σ
  · intro i
    change e (p (σ i)) = V.incidence (.inl (leaf i))
    have hs : p (σ i) = q i := (η (q i) ⟨i,rfl⟩).property
    rw [hs,e.apply_symm_apply]


/-- The original edge labels of an opened tree index its full edge set. -/
def openedPantsTreeEdgeEquiv {m s k : ℕ} (U : OpenedPantsTree m s k) :
    Fin s ≃ (graph (pantsCutOfIncidence U.incidence)).edgeSet :=
  (Equiv.ofInjective (edgePair (pantsCutOfIncidence U.incidence)) U.edgeLabels).trans
    ((Equiv.refl _).subtypeEquiv (fun e => by
      change e ∈ range (edgePair (pantsCutOfIncidence U.incidence)) ↔
        e ∈ (graph (pantsCutOfIncidence U.incidence)).edgeSet
      rw [edgeSet_pantsCutOfIncidence U.incidence U.noLoops]))

/-- After aligning individual leaves, the internal cuffs agree as labelled
edges and every choice of signed half-side is recorded explicitly. -/
theorem exists_opened_pants_tree_framed_path_match {m s k m' s' k' : ℕ}
    (U : OpenedPantsTree m s k) (V : OpenedPantsTree m' s' k') (leaf : Fin m ≃ Fin m')
    (e : graph (pantsCutOfIncidence U.incidence) ≃g graph (pantsCutOfIncidence V.incidence)) :
    ∃ (σ : Equiv.Perm (Fin m)) (ℓ : Fin s ≃ Fin s') (flip : Fin s → Bool),
      Relation.ReflTransGen cuspSlide U.incidence (relabelCuspSlots U.incidence σ) ∧
      (∀ i : Fin m, e ((relabelCuspSlots U.incidence σ) (.inl i)) = V.incidence (.inl (leaf i))) ∧
      ∀ (i : Fin s) (j : Fin 2), e ((relabelCuspSlots U.incidence σ) (.inr (i,j))) =
        V.incidence (.inr (ℓ i,if flip i then j.rev else j)) := by
  classical
  obtain ⟨σ,hChain,hLeaves⟩ := finite_cusp_slides_match_opened_pants_leaf_labels U V leaf e
  let E₀ := openedPantsTreeEdgeEquiv U
  let E₁ := openedPantsTreeEdgeEquiv V
  let ℓ := E₀.trans (e.mapEdgeSet.trans E₁.symm)
  let flip (i : Fin s) := decide (e (U.incidence (.inr (i,0))) = V.incidence (.inr (ℓ i,1)))
  refine ⟨σ,ℓ,flip,hChain,hLeaves,?_⟩
  intro i j
  have hEdge : (E₁ (ℓ i)).val = (e.mapEdgeSet (E₀ i)).val := by
    exact congrArg Subtype.val (E₁.apply_symm_apply _)
  change s(V.incidence (.inr (ℓ i,0)),V.incidence (.inr (ℓ i,1))) =
    s(e (U.incidence (.inr (i,0))),e (U.incidence (.inr (i,1)))) at hEdge
  have hCases := Sym2.eq_iff.mp hEdge.symm
  change e (U.incidence (.inr (i,j))) = V.incidence (.inr (ℓ i,if flip i then j.rev else j))
  obtain ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ := hCases
  · have hf : flip i = false := by simp [flip,h₀,V.noLoops]
    rw [hf]
    fin_cases j
    · exact h₀
    · exact h₁
  · have hf : flip i = true := by simp [flip,h₀]
    rw [hf]
    fin_cases j
    · exact h₀
    · exact h₁

end WP.V5.BoundaryRelabelProposal
