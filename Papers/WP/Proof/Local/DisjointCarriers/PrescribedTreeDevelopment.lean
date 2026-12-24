import Papers.WP.Proof.Local.DisjointCarriers.PrescribedCuffSewing
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGraph

/-! Develop the actual prescribed cores in one half-plane along every edge
of a tree of geodesic-boundary gluings. Each original edge keeps its own twist. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel.Axial
open WP.RandomGeometry.PlanarCut

private def inverseWalkMotion {V K : Type*} [Group K] {T : SimpleGraph V}
    (step : ∀ {a b}, T.Adj a b → K) : {a b : V} → T.Walk a b → K
  | _,_,.nil => 1
  | _,_,.cons h p => (step h)⁻¹ * inverseWalkMotion step p

private theorem inverseWalkMotion_concat {V K : Type*} [Group K] {T : SimpleGraph V}
    (step : ∀ {a b}, T.Adj a b → K) {a b c : V} (p : T.Walk a b) (h : T.Adj b c) :
    inverseWalkMotion step (p.concat h) = inverseWalkMotion step p * (step h)⁻¹ := by
  induction p with
  | nil => simp [SimpleGraph.Walk.concat_nil,inverseWalkMotion]
  | cons h' p ih =>
    rw [SimpleGraph.Walk.concat_cons]
    simp only [inverseWalkMotion, ih, mul_assoc]

private theorem exists_tree_placement {V K : Type*} [Group K] {T : SimpleGraph V}
    (hT : T.IsTree) (root : V) (step : ∀ {a b}, T.Adj a b → K)
    (hInv : ∀ {a b} (h : T.Adj a b), step h.symm = (step h)⁻¹) :
    ∃ q : V → K, q root = 1 ∧ ∀ {a b} (h : T.Adj a b), q b * step h = q a := by
  classical
  choose path hPath hUnique using hT.existsUnique_path root
  let q (a : V) := inverseWalkMotion step (path a)
  refine ⟨q,?_ ,?_⟩
  · have hroot : path root = SimpleGraph.Walk.nil :=
      (hUnique root SimpleGraph.Walk.nil (by simp)).symm
    simp [q,hroot,inverseWalkMotion]
  · intro a b hab
    by_cases ha : a ∈ (path b).support
    · have h := hT.isAcyclic.path_concat (hPath a) (hPath b) hab ha
      dsimp only [q]
      rw [h, inverseWalkMotion_concat, mul_assoc, inv_mul_cancel, mul_one]
    · have hb := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
        (hPath a) (hPath b) hab ha
      have h := hT.isAcyclic.path_concat (hPath b) (hPath a) hab.symm hb
      dsimp only [q]
      rw [h, inverseWalkMotion_concat, hInv hab, inv_inv]

variable {n r : ℕ} (D : MulticurveCutData n r)

private theorem graph_adj_edge {a b : Fin D.components} (hab : (graph D).Adj a b) :
    ∃ e, edgePair D e = s(a,b) := by
  obtain ⟨_,e,he | he⟩ := hab
  · exact ⟨e,Sym2.eq_iff.mpr (Or.inl he)⟩
  · exact ⟨e,Sym2.eq_iff.mpr (Or.inr ⟨he.2,he.1⟩)⟩

private def chosenPairEdge (e : range (edgePair D)) : Fin r :=
  e.property.choose

private def treeEdge {a b : Fin D.components} (hab : (graph D).Adj a b) : Fin r :=
  chosenPairEdge D ⟨s(a,b),graph_adj_edge D hab⟩

private theorem treeEdge_spec {a b : Fin D.components} (hab : (graph D).Adj a b) :
    edgePair D (treeEdge D hab) = s(a,b) :=
  (graph_adj_edge D hab).choose_spec

private theorem treeEdge_reverse {a b : Fin D.components} (hab : (graph D).Adj a b) :
    treeEdge D hab.symm = treeEdge D hab :=
  congrArg (chosenPairEdge D) (Subtype.ext Sym2.eq_swap)

private def seamMotion {K : Type*} [Group K] (g : Fin r → K) {a b : Fin D.components} (hab : (graph D).Adj a b) :
    K :=
  if D.edgeVertex (treeEdge D hab,0) = a then g (treeEdge D hab) else (g (treeEdge D hab))⁻¹

private theorem seamMotion_inv {K : Type*} [Group K] (g : Fin r → K)
    {a b : Fin D.components} (hab : (graph D).Adj a b) :
    seamMotion D g hab.symm = (seamMotion D g hab)⁻¹ := by
  have he := treeEdge_reverse D hab
  let e := treeEdge D hab
  dsimp only [seamMotion]
  rw [he]
  rcases Sym2.eq_iff.mp (treeEdge_spec D hab) with h | h
  · have he₀ : D.edgeVertex (e,0) = a := h.1
    have he₁ : D.edgeVertex (e,0) ≠ b := he₀.trans_ne hab.ne
    simp [e] at he₀ he₁
    rw [ite_eq_right he₁,ite_eq_left he₀]
  · have he₀ : D.edgeVertex (e,0) = b := h.1
    have he₁ : D.edgeVertex (e,0) ≠ a := he₀.trans_ne hab.ne'
    simp [e] at he₀ he₁
    rw [ite_eq_left he₀,ite_eq_right he₁,inv_inv]

private theorem exists_labelled_tree_placement (hc : D.ConnectedWithin Finset.univ)
    (hBridge : ∀ e, ∃ U, D.IsSide e U) (root : Fin D.components) (g : Fin r → PSL2) :
    ∃ q : Fin D.components → PSL2, q root = 1 ∧
      ∀ e, q (D.edgeVertex (e,1)) * g e = q (D.edgeVertex (e,0)) := by
  have h := graph_isTree D hc hBridge
  have hi := edgePair_injective D hBridge
  obtain ⟨q,hq,hQ⟩ := exists_tree_placement h root (seamMotion D g) (seamMotion_inv D g)
  refine ⟨q,hq,fun e => ?_⟩
  have he : (graph D).Adj (D.edgeVertex (e,0)) (D.edgeVertex (e,1)) :=
    ⟨endpoints_ne D hBridge e,e,Or.inl ⟨rfl,rfl⟩⟩
  have hs : treeEdge D he = e := hi (treeEdge_spec D he)
  simpa [seamMotion,hs] using hQ he

/-- Normalize the chosen edge words on any prescribed labelled tree. -/
theorem placement_on_original_labelled_tree {K : Type*} [Group K]
    (T : SimpleGraph (Fin D.components)) (hT : T.IsTree) (label : T.edgeSet → Fin r)
    (hLabel : ∀ e, edgePair D (label e) = e.val) (root : Fin D.components) (g : Fin r → K) :
    ∃ q : Fin D.components → K, q root = 1 ∧
      ∀ e, q (D.edgeVertex (label e,1)) * g (label e) = q (D.edgeVertex (label e,0)) := by
  let sel {a b : Fin D.components} (h : T.Adj a b) := label ⟨s(a,b),T.mem_edgeSet.mpr h⟩
  let step {a b : Fin D.components} (h : T.Adj a b) : K :=
    if D.edgeVertex (sel h,0) = a then g (sel h) else (g (sel h))⁻¹
  have hSel {a b : Fin D.components} (h : T.Adj a b) : edgePair D (sel h) = s(a,b) := hLabel _
  have hInv {a b : Fin D.components} (h : T.Adj a b) : step h.symm = (step h)⁻¹ := by
    have he : sel h.symm = sel h := congrArg label (Subtype.ext Sym2.eq_swap)
    dsimp only [step]
    rw [he]
    obtain ⟨ha,hb⟩ | ⟨ha,hb⟩ := Sym2.eq_iff.mp (hSel h)
    · rw [ite_eq_right (ha.trans_ne h.ne),ite_eq_left ha]
    · rw [ite_eq_left ha,ite_eq_right (ha.trans_ne h.ne'),inv_inv]
  obtain ⟨q,hRoot,hStep⟩ := exists_tree_placement hT root step (fun h => hInv h)
  refine ⟨q,hRoot,fun e => ?_⟩
  let i := label e
  have h : T.Adj (D.edgeVertex (i,0)) (D.edgeVertex (i,1)) := by
    apply T.mem_edgeSet.mp
    change edgePair D (label e) ∈ T.edgeSet
    rw [hLabel]
    exact e.property
  have hi : sel h = i := congrArg label (Subtype.ext (hLabel e))
  have hAct := hStep h
  change q (D.edgeVertex (i,1)) *
    (if D.edgeVertex (sel h,0) = D.edgeVertex (i,0) then g (sel h) else (g (sel h))⁻¹) =
    q (D.edgeVertex (i,0)) at hAct
  simpa only [hi,ite_true] using hAct

/-- Any actual original edge joining distinct pieces can be made the
named edge of the normalized spanning tree, even with parallel edges. -/
theorem original_labelled_spanning_tree_through_edge
    (hc : D.ConnectedWithin Finset.univ) (i : Fin r)
    (hi : D.edgeVertex (i,0) ≠ D.edgeVertex (i,1)) :
    ∃ (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r),
      T ≤ graph D ∧ T.IsTree ∧ (∀ e, edgePair D (label e) = e.val) ∧ ∃ e, label e = i := by
  let a := D.edgeVertex (i,0)
  let b := D.edgeVertex (i,1)
  have hAdj : (graph D).Adj a b := ⟨hi,i,Or.inl ⟨rfl,rfl⟩⟩
  have hSub : SimpleGraph.edge a b ≤ graph D := by
    intro u v h
    obtain ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩ := (SimpleGraph.edge_adj a b u v).mp h
    · exact hAdj
    · exact hAdj.symm
  have hNo : ¬ (⊥ : SimpleGraph (Fin D.components)).Reachable a b := by
    rwa [SimpleGraph.reachable_bot]
  have hForest : (SimpleGraph.edge a b).IsAcyclic := by
    simpa only [bot_sup_eq] using SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hNo SimpleGraph.isAcyclic_bot
  obtain ⟨T,hE,hSubT,hTree⟩ := (graph_connected D hc).exists_isTree_le_of_le_of_isAcyclic hSub hForest
  have hMem (e : Sym2 (Fin D.components)) : e ∈ T.edgeSet → e ∈ range (edgePair D) := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      exact graph_adj_edge D (hSubT (T.mem_edgeSet.mp h))
  let label (e : T.edgeSet) := if e.val = edgePair D i then i else chosenPairEdge D ⟨e.val,hMem e.val e.property⟩
  have hLabel (e : T.edgeSet) : edgePair D (label e) = e.val := by
    by_cases he : e.val = edgePair D i
    · simp [label,he]
    · simpa only [label,he,ite_false,chosenPairEdge] using (hMem e.val e.property).choose_spec
  have hE₀ : (SimpleGraph.edge a b).Adj a b := by
    rw [SimpleGraph.edge_adj]
    exact ⟨Or.inl ⟨rfl,rfl⟩,hi⟩
  have hm : edgePair D i ∈ T.edgeSet := T.mem_edgeSet.mpr (hE hE₀)
  exact ⟨T,label,hSubT,hTree,hLabel,⟨⟨edgePair D i,hm⟩,by simp [label]⟩⟩

#print axioms placement_on_original_labelled_tree
#print axioms original_labelled_spanning_tree_through_edge

/-- Fix a labelled spanning tree once for a group-valued family of
edge motions, including the group of continuous maps. -/
theorem labelled_spanning_tree_placement_of_group {K : Type*} [Group K] (hc : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) (g : Fin r → K) :
    ∃ T : SimpleGraph (Fin D.components), T ≤ graph D ∧ T.IsTree ∧
      ∃ (label : T.edgeSet → Fin r) (q : Fin D.components → K),
        (∀ e, edgePair D (label e) = e.val) ∧ q root = 1 ∧
        ∀ e, q (D.edgeVertex (label e,1)) * g (label e) = q (D.edgeVertex (label e,0)) := by
  obtain ⟨T,hT,ht⟩ := (graph_connected D hc).exists_isTree_le
  let step {a b : Fin D.components} (hab : T.Adj a b) := seamMotion D g (hT hab)
  obtain ⟨q,hRoot,hQ⟩ := exists_tree_placement ht root step
    (fun h => seamMotion_inv D g (hT h))
  have hMem (e : Sym2 (Fin D.components)) : e ∈ T.edgeSet → e ∈ range (edgePair D) := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      exact graph_adj_edge D (hT (T.mem_edgeSet.mp h))
  let label (e : T.edgeSet) := chosenPairEdge D ⟨e.val,hMem e.val e.property⟩
  have hLabel (e : T.edgeSet) : edgePair D (label e) = e.val :=
    (hMem e.val e.property).choose_spec
  refine ⟨T,hT,ht,label,q,hLabel,hRoot,fun e => ?_⟩
  let i := label e
  have hAdj : T.Adj (D.edgeVertex (i,0)) (D.edgeVertex (i,1)) := by
    apply T.mem_edgeSet.mp
    change edgePair D (label e) ∈ T.edgeSet
    rw [hLabel]
    exact e.property
  have hChosen : treeEdge D (hT hAdj) = i :=
    congrArg (chosenPairEdge D) (Subtype.ext (hLabel e))
  have hPlace := hQ hAdj
  change q (D.edgeVertex (i,1)) * seamMotion D g (hT hAdj) = q (D.edgeVertex (i,0)) at hPlace
  simpa [seamMotion,hChosen] using hPlace

theorem labelled_spanning_tree_placement (hc : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) (g : Fin r → PSL2) :
    ∃ T : SimpleGraph (Fin D.components), T ≤ graph D ∧ T.IsTree ∧
      ∃ (label : T.edgeSet → Fin r) (q : Fin D.components → PSL2),
        (∀ e, edgePair D (label e) = e.val) ∧ q root = 1 ∧
        ∀ e, q (D.edgeVertex (label e,1)) * g (label e) = q (D.edgeVertex (label e,0)) :=
  labelled_spanning_tree_placement_of_group D hc root g

#print axioms labelled_spanning_tree_placement_of_group

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hcB : CompleteAmbient B} {S : SourceBundle B hcB}
  (W₀ : ClassicalWPSource S)
  (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  (x : PositiveLengths r)

local notation "v₀" e => D.edgeVertex (e,0)
local notation "v₁" e => D.edgeVertex (e,1)

/-- One placement of all prescribed representations gives the original
opposite seams on every tree edge, including positive-dimensional pieces.
It identifies all real arclength parameters at the prescribed twist and
all powers of the two primitive boundary holonomies. -/
theorem actual_prescribed_tree_cuffs_develop (hc : D.ConnectedWithin Finset.univ)
    (hBridge : ∀ e, ∃ U, D.IsSide e U) (root : Fin D.components)
    (ρ : ∀ c, PieceRepresentation W₀ D st x.val c) (τ : Fin r → ℝ) :
    ∃ q : Fin D.components → PSL2, q root = 1 ∧
      ∀ e, ∃ (P Q : SL(2, ℝ)) (sa sb : ℤ),
        let a := prescribedCuffDeck W₀ D st x ρ e 0
        let b := prescribedCuffDeck W₀ D st x ρ e 1
        let H := (ρ (v₀ e)).val.hom.range
        let K := (ρ (v₁ e)).val.hom.range
        (sa = 1 ∨ sa = -1) ∧ (sb = 1 ∨ sb = -1) ∧
        axisSet a = range (conjugateAxis P) ∧ axisSet b = range (conjugateAxis Q) ∧
        (∀ t, q (v₀ e) • conjugateAxis P t = q (v₁ e) • conjugateAxis Q (τ e - t)) ∧
        ((fun z : ℍ => q (v₀ e) • z) '' coreDomain H) ∩
          ((fun z : ℍ => q (v₁ e) • z) '' coreDomain K) =
          (fun z : ℍ => q (v₁ e) • z) '' axisSet b ∧
        ∀ k : ℤ, q (v₀ e) * (a ^ sa) ^ k * (q (v₀ e))⁻¹ =
          q (v₁ e) * (b ^ sb) ^ (-k) * (q (v₁ e))⁻¹ := by
  classical
  have h := actual_prescribed_tuple_cuff_sewing W₀ D st x ρ τ
  choose P Q g sa sb hsa hsb ha hb hSeam hInter hCyclic using h
  obtain ⟨q,hRoot,hq⟩ := exists_labelled_tree_placement D hc hBridge root g
  refine ⟨q,hRoot,fun e => ⟨P e,Q e,sa e,sb e,hsa e,hsb e,ha e,hb e,?_,?_,?_⟩⟩
  · intro t
    rw [← hq e,mul_smul,hSeam e]
  · have hMove :
        (fun z : ℍ => q (v₀ e) • z) '' coreDomain (ρ (v₀ e)).val.hom.range =
          (fun z : ℍ => q (v₁ e) • z) ''
            ((fun z : ℍ => g e • z) '' coreDomain (ρ (v₀ e)).val.hom.range) := by
      rw [image_image]
      simp only [← mul_smul, hq e]
    rw [hMove, ← image_inter (MulAction.injective (q (v₁ e))), hInter e]
  · intro k
    let a := prescribedCuffDeck W₀ D st x ρ e 0
    calc
      _ = q (v₁ e) * (g e * (a ^ sa e) ^ k * (g e)⁻¹) * (q (v₁ e))⁻¹ := by
        rw [← hq e]
        dsimp only [a]
        group
      _ = _ := congrArg (fun z => q (v₁ e) * z * (q (v₁ e))⁻¹) (hCyclic e k)

/-- For the full connected gluing graph, each chosen spanning-tree edge
has identity transition after placement. Every original edge, including
each remaining parallel edge or self-loop, has its actual seam map in
the common coordinate. It matches arclength at the input twist and
conjugates the oriented boundary powers. -/
theorem actual_prescribed_graph_stable_letters (hc : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) (ρ : ∀ c, PieceRepresentation W₀ D st x.val c) (τ : Fin r → ℝ) :
    ∃ T : SimpleGraph (Fin D.components), T ≤ graph D ∧ T.IsTree ∧
      ∃ (label : T.edgeSet → Fin r) (q : Fin D.components → PSL2) (f : Fin r → PSL2),
        (∀ e, edgePair D (label e) = e.val) ∧ q root = 1 ∧ (∀ e, f (label e) = 1) ∧
        ∀ e, ∃ (P Q : SL(2, ℝ)) (sa sb : ℤ),
          let a := prescribedCuffDeck W₀ D st x ρ e 0
          let b := prescribedCuffDeck W₀ D st x ρ e 1
          let H := (ρ (v₀ e)).val.hom.range
          let K := (ρ (v₁ e)).val.hom.range
          (sa = 1 ∨ sa = -1) ∧ (sb = 1 ∨ sb = -1) ∧
          axisSet a = range (conjugateAxis P) ∧ axisSet b = range (conjugateAxis Q) ∧
          (∀ t, f e • (q (v₀ e) • conjugateAxis P t) = q (v₁ e) • conjugateAxis Q (τ e - t)) ∧
          ((fun z : ℍ => f e • (q (v₀ e) • z)) '' coreDomain H) ∩
            ((fun z : ℍ => q (v₁ e) • z) '' coreDomain K) =
            (fun z : ℍ => q (v₁ e) • z) '' axisSet b ∧
          ∀ k : ℤ, f e * (q (v₀ e) * (a ^ sa) ^ k * (q (v₀ e))⁻¹) * (f e)⁻¹ =
            q (v₁ e) * (b ^ sb) ^ (-k) * (q (v₁ e))⁻¹ := by
  classical
  have h := actual_prescribed_tuple_cuff_sewing W₀ D st x ρ τ
  choose P Q g sa sb hsa hsb ha hb hSeam hInter hCyclic using h
  obtain ⟨T,hT,ht,label,q,hLabel,hRoot,hq⟩ := labelled_spanning_tree_placement D hc root g
  let f (e : Fin r) := q (v₁ e) * g e * (q (v₀ e))⁻¹
  have hf (e : Fin r) : f e * q (v₀ e) = q (v₁ e) * g e := by
    dsimp only [f]
    group
  refine ⟨T,hT,ht,label,q,f,hLabel,hRoot,fun e => ?_,fun e => ?_⟩
  · simp only [f,hq e,mul_inv_cancel]
  · refine ⟨P e,Q e,sa e,sb e,hsa e,hsb e,ha e,hb e,?_,?_,?_⟩
    · intro t
      rw [← mul_smul,hf e,mul_smul,hSeam e]
    · have hMove :
          (fun z : ℍ => f e • (q (v₀ e) • z)) '' coreDomain (ρ (v₀ e)).val.hom.range =
            (fun z : ℍ => q (v₁ e) • z) ''
              ((fun z : ℍ => g e • z) '' coreDomain (ρ (v₀ e)).val.hom.range) := by
        rw [image_image]
        simp only [← mul_smul,hf e]
      rw [hMove, ← image_inter (MulAction.injective (q (v₁ e))), hInter e]
    · intro k
      let a := prescribedCuffDeck W₀ D st x ρ e 0
      calc
        _ = (f e * q (v₀ e)) * (a ^ sa e) ^ k * (f e * q (v₀ e))⁻¹ := by
          dsimp only [a]
          group
        _ = q (v₁ e) * (g e * (a ^ sa e) ^ k * (g e)⁻¹) * (q (v₁ e))⁻¹ := by
          rw [hf e]
          group
        _ = _ := congrArg (fun z => q (v₁ e) * z * (q (v₁ e))⁻¹) (hCyclic e k)

end WP.V5.Stage1.DisjointCarriers
