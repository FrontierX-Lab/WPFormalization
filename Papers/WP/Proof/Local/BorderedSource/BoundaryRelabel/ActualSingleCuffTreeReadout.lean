import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeReferenceCuffSides
import Papers.WP.Proof.Local.CutTree.TreeActionHolonomy

/-! The original single FN cuff has exactly the vertex and edge data
read from the already constructed actual dual tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function Topology MulAction
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint

variable (Γ : SurfaceGroup) (a : PSLAxis Γ)
local notation "cut" => (fun _ : Fin 1 => a)

/-- The native dual-tree vertices and FN component vertices use the
same actual open complement. -/
def actualSingleCutComponentEquiv : FN.CutComponent a ≃ CutTree.Vertex Γ cut :=
  let J : FN.CutPoint a ≃ₜ CutTree.CutPoint Γ cut :=
    Homeomorph.setCongr (singleton_physical_cutOpen Γ a).symm
  Equiv.ofBijective J.continuous.connectedComponentsMap (by
    constructor
    · intro c d h
      obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨q,rfl⟩ := ConnectedComponents.surjective_coe d
      have hh := congrArg J.symm.continuous.connectedComponentsMap h
      change ConnectedComponents.mk (J.symm (J p)) =
        ConnectedComponents.mk (J.symm (J q)) at hh
      simpa only [J.symm_apply_apply] using hh
    · intro c
      obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
      exact ⟨ConnectedComponents.mk (J.symm p),congrArg ConnectedComponents.mk (J.apply_symm_apply p)⟩)

theorem actualSingleCutComponentEquiv_region (c : FN.CutComponent a) :
    CutTree.componentRegion Γ cut (actualSingleCutComponentEquiv Γ a c) = FN.componentRegion a c := by
  let J : FN.CutPoint a ≃ₜ CutTree.CutPoint Γ cut :=
    Homeomorph.setCongr (singleton_physical_cutOpen Γ a).symm
  let H := actualSingleCutComponentEquiv Γ a
  have he (p : FN.CutPoint a) : H (ConnectedComponents.mk p) = ConnectedComponents.mk (J p) := rfl
  ext x
  constructor
  · rintro ⟨hx,hX⟩
    refine ⟨J.symm ⟨x,hx⟩,H.injective ?_,rfl⟩
    rw [he,J.apply_symm_apply]
    exact hX
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(J p).property,(he p).symm.trans (congrArg H hp)⟩

theorem actualSingleCutComponentEquiv_stabilizer (c : FN.CutComponent a) :
    stabilizer (Deck Γ) (actualSingleCutComponentEquiv Γ a c) = FN.componentStabilizer a c := by
  ext d
  change d ∈ CutTree.componentStabilizer Γ cut (actualSingleCutComponentEquiv Γ a c) ↔
    d ∈ FN.componentStabilizer a c
  rw [CutTree.mem_componentStabilizer_iff_region Γ cut,actualSingleCutComponentEquiv_region]
  rfl

/-- The selected actual cuff and named sides determine the two endpoint
orbits and the exact common edge stabilizer in the original dual tree. -/
theorem actual_single_cuff_tree_readout
    (D : CutSides a) (hSimple : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period)) :
    let H := actualSingleCutComponentEquiv Γ a
    let A := H D.left
    let B := H D.right
    let T := CutTree.dualGraph Γ cut
    T.IsTree ∧
    T.Adj A B ∧
    (∀ d : Deck Γ, ∀ x y, T.Adj x y → T.Adj (d • x) (d • y)) ∧
    (∀ x y, T.Adj x y →
      CutTree.orbitDirectedEdge (Γ := Deck Γ) A B x y ∨ CutTree.orbitDirectedEdge (Γ := Deck Γ) A B y x) ∧
    (∀ x, (∃ d : Deck Γ, d • A = x) ∨ (∃ d : Deck Γ, d • B = x)) ∧
    (¬CutTree.orbitDirectedEdge (Γ := Deck Γ) A B B A) ∧
    CutTree.edgeStabilizer Γ cut A B = FN.wallStabilizer a := by
  let H := actualSingleCutComponentEquiv Γ a
  let A := H D.left
  let B := H D.right
  let T := CutTree.dualGraph Γ cut
  let L := CutTree.originalLiftedWall Γ cut 0 1
  have hCut : CutTree.IsSimpleCut Γ cut := by
    refine ⟨fun _ => hSimple,fun i j h => ?_⟩
    exact (h (Subsingleton.elim _ _)).elim
  have hT := CutTree.Classical.dual_cut_tree Γ cut hCut
  have hL : L.val = axisWall a := by
    change (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range a.axis = _
    simp only [Subgroup.coe_one,one_smul,image_id',axisWall]
  have ha : L.val ⊆ frontier (CutTree.componentRegion Γ cut A) := by
    rw [hL,actualSingleCutComponentEquiv_region]
    exact D.leftFrontier
  have hb : L.val ⊆ frontier (CutTree.componentRegion Γ cut B) := by
    rw [hL,actualSingleCutComponentEquiv_region]
    exact D.rightFrontier
  have hNe : A ≠ B := by
    intro he
    have h := H.injective he
    obtain ⟨p,hp⟩ := ConnectedComponents.surjective_coe D.left
    have hpA : p.val ∈ FN.componentRegion a D.left := ⟨p,hp,rfl⟩
    obtain ⟨u,hu,ue⟩ := D.leftSide hpA
    obtain ⟨v,hv,ve⟩ := D.rightSide (h ▸ hpA)
    have heuv := (isometry_smul ℍ D.normalization).injective (ue.trans ve.symm)
    subst v
    exact (show u.re < 0 from hu).not_gt (show 0 < u.re from hv)
  have hAB : T.Adj A B := ⟨hNe,L,ha,hb⟩
  have hEdges (x y : CutTree.Vertex Γ cut) (hxy : T.Adj x y) :
      CutTree.orbitDirectedEdge (Γ := Deck Γ) A B x y ∨ CutTree.orbitDirectedEdge (Γ := Deck Γ) A B y x := by
    obtain ⟨hNeXY,L',hx,hy⟩ := hxy
    obtain ⟨i,d,hLd⟩ := L'.property
    have hTranslate : L' = CutTree.moveWall Γ cut d L := by
      apply Subtype.ext
      rw [hLd]
      change (fun z : ℍ => (d : PSL2) • z) '' range a.axis =
        (fun z : ℍ => (d : PSL2) • z) '' L.val
      rw [hL]
      rfl
    have ha' := CutTree.moveWall_frontier Γ cut d L ha
    have hb' := CutTree.moveWall_frontier Γ cut d L hb
    have hAB' : d • A ≠ d • B := fun h => hNe ((CutTree.componentAction Γ cut d).injective h)
    rw [←hTranslate] at ha' hb'
    rcases CutTree.same_wall_neighbor_pairs Γ cut hCut L' hNeXY hAB' hx hy ha' hb' with h | h
    · exact Or.inl ⟨d,h.1.symm,h.2.symm⟩
    · exact Or.inr ⟨d,h.2.symm,h.1.symm⟩
  have hCover (x : CutTree.Vertex Γ cut) :
      (∃ d : Deck Γ, d • A = x) ∨ (∃ d : Deck Γ, d • B = x) := by
    by_cases hx : x = A
    · exact Or.inl ⟨1,(one_smul _ _).trans hx.symm⟩
    · obtain ⟨p⟩ := (hT.1.connected x A)
      rcases hEdges x p.snd (p.adj_snd (p.not_nil_of_ne hx)) with ⟨d,hd,_⟩ | ⟨d,_,hd⟩
      · exact Or.inl ⟨d,hd⟩
      · exact Or.inr ⟨d,hd⟩
  have hNo : ¬ CutTree.orbitDirectedEdge (Γ := Deck Γ) A B B A :=
    fun ⟨d,hA,hB⟩ => hT.2.2.1 d A B hAB ⟨hA,hB⟩
  have hStab : CutTree.wallStabilizer Γ cut L = FN.wallStabilizer a := by
    ext d
    rw [CutTree.mem_wallStabilizer_iff_move,Subtype.ext_iff]
    change (fun z : ℍ => (d : PSL2) • z) '' L.val = L.val ↔ _
    rw [hL]
    rfl
  exact ⟨hT.1,hAB,fun d x y => (hT.2.1 d x y).mpr,hEdges,hCover,hNo,
    (CutTree.wallStabilizer_eq_edgeStabilizer Γ cut hCut L hNe ha hb).symm.trans hStab⟩

#print axioms actualSingleCutComponentEquiv_region
#print axioms actualSingleCutComponentEquiv_stabilizer
#print axioms actual_single_cuff_tree_readout

end WP.V5.Local.BorderedSource
