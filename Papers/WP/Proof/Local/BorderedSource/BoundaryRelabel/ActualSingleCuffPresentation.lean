import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout
import Papers.WP.Proof.Local.CutTree.TreeHNNExtension
import Papers.WP.Proof.Local.CutTree.TreeAmalgamExtension

/-! The actual physical single-cuff decomposition supplies the
original amalgam or HNN presentation on its literal stabilizers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

open Set Function Topology MulAction
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

/-- Every original simple physical cuff has its actual original
single-cuff presentation, without assuming an FN chart. -/
theorem actual_single_cuff_has_presentation
    (Γ : SurfaceGroup) (a : PSLAxis Γ) (D : CutSides a)
    (hSimple : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period)) :
    SeparatingPresentation.{0} D ∨ ∃ S : NonseparatingSides D, NonseparatingPresentation.{0} S := by
  classical
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let H := actualSingleCutComponentEquiv Γ a
  let A := H D.left
  let B := H D.right
  let T := CutTree.dualGraph Γ cut
  let L₀ := CutTree.originalLiftedWall Γ cut 0 1
  have hCut : CutTree.IsSimpleCut Γ cut := by
    refine ⟨fun _ => hSimple,fun i j hij => ?_⟩
    exact (hij (Subsingleton.elim _ _)).elim
  have hRegA := actualSingleCutComponentEquiv_region Γ a D.left
  have hRegB := actualSingleCutComponentEquiv_region Γ a D.right
  have hStabA := actualSingleCutComponentEquiv_stabilizer Γ a D.left
  have hStabB := actualSingleCutComponentEquiv_stabilizer Γ a D.right
  obtain ⟨hT,hAB,hAct,hEdges,hOrbits,hNoInv,hWall⟩ := actual_single_cuff_tree_readout Γ a D hSimple
  have hL₀ : L₀.val = axisWall a := by
    change (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range a.axis = _
    simp only [Subgroup.coe_one,one_smul,image_id',axisWall]
  have hLA : L₀.val ⊆ frontier (CutTree.componentRegion Γ cut A) := by
    rw [hL₀,hRegA]
    exact D.leftFrontier
  have hLB : L₀.val ⊆ frontier (CutTree.componentRegion Γ cut B) := by
    rw [hL₀,hRegB]
    exact D.rightFrontier
  have hImage (d : Deck Γ) : d • A = B ↔
      (fun z : ℍ => (d : PSL2) • z) '' FN.componentRegion a D.left = FN.componentRegion a D.right := by
    rw [←hRegA,←hRegB,←CutTree.componentRegion_move]
    exact (CutTree.componentRegion_injective Γ cut).eq_iff.symm
  by_cases hSep : IsSeparatingCut D
  · refine Or.inl ⟨hSep,?_⟩
    intro K _ f g hAgreement
    let fA := f.comp (Subgroup.inclusion hStabA.le)
    let gB := g.comp (Subgroup.inclusion hStabB.le)
    have hCommon (d : Deck Γ) (hA : d • A = A) (hB : d • B = B) : fA ⟨d,hA⟩ = gB ⟨d,hB⟩ := by
      let z : FN.wallStabilizer a := ⟨d,hWall ▸ ⟨hA,hB⟩⟩
      exact hAgreement z
    have hSeparate (d : Deck Γ) : d • A ≠ B := fun hd => hSep d ((hImage d).mp hd)
    obtain ⟨F,hFA,hFB⟩ := CutTree.tree_action_two_vertex_amalgam_extension
      hT hAct A B hAB hOrbits hSeparate hEdges fA gB hCommon
    have hF₀ (v : FN.componentStabilizer a D.left) : F v.val = f v :=
      hFA ⟨v.val,hStabA.symm ▸ v.property⟩
    have hF₁ (v : FN.componentStabilizer a D.right) : F v.val = g v :=
      hFB ⟨v.val,hStabB.symm ▸ v.property⟩
    refine ⟨F,⟨hF₀,hF₁⟩,?_⟩
    intro F' hF'
    let Q := F'.eqLocus F
    have hN₀ : FN.componentStabilizer a D.left ≤ Q :=
      fun v hv => (hF'.1 ⟨v,hv⟩).trans (hF₀ ⟨v,hv⟩).symm
    have hN₁ : FN.componentStabilizer a D.right ≤ Q :=
      fun v hv => (hF'.2 ⟨v,hv⟩).trans (hF₁ ⟨v,hv⟩).symm
    let C (i : Bool) : CutTree.Vertex Γ cut := if i then B else A
    have hInj : Injective (CutTree.downstairsComponent Γ cut ∘ C) := by
      intro x y h
      cases x <;> cases y
      · rfl
      · have he : CutTree.downstairsComponent Γ cut A = CutTree.downstairsComponent Γ cut B := h
        obtain ⟨d,hd⟩ := (CutTree.Classical.downstairs_component_orbit Γ cut hCut A B).mp he
        exact (hSeparate d hd).elim
      · have he : CutTree.downstairsComponent Γ cut A = CutTree.downstairsComponent Γ cut B := h.symm
        obtain ⟨d,hd⟩ := (CutTree.Classical.downstairs_component_orbit Γ cut hCut A B).mp he
        exact (hSeparate d hd).elim
      · rfl
    have hChamber (x : Bool) : CutTree.componentStabilizer Γ cut (C x) ≤ Q := by
      cases x
      · exact le_trans hStabA.le hN₀
      · exact le_trans hStabB.le hN₁
    have hFull := CutTree.actual_cut_graph_deck_generated Γ cut hCut false C hInj
      (fun _ => false) (fun _ => true) (fun _ => 1) (fun _ => 1)
      (fun _ => by
        change (1 : Deck Γ) • A ≠ B ∧
          L₀.val ⊆ frontier (CutTree.componentRegion Γ cut ((1 : Deck Γ) • A)) ∧
          L₀.val ⊆ frontier (CutTree.componentRegion Γ cut B)
        rw [one_smul]
        exact ⟨hAB.ne,hLA,hLB⟩)
      Q hChamber (fun _ => Q.one_mem)
    ext d
    change d ∈ Q
    rw [hFull]
    exact Subgroup.mem_top d
  · have hSame : ∃ d : Deck Γ, (fun z : ℍ => (d : PSL2) • z) '' FN.componentRegion a D.left =
        FN.componentRegion a D.right := by
      exact not_forall_not.mp hSep
    obtain ⟨d,hD⟩ := hSame
    have hMove : d • A = B := (hImage d).mpr hD
    let S : NonseparatingSides D :=
      { stableLetter := d
        sideImage := hD
        conjugateEdgeLeft := fun e => by
          have he₀ : e.val ∈ stabilizer (Deck Γ) B := hStabB.symm ▸ D.edgeRight e.property
          have he : e.val • B = B := he₀
          have hk : d⁻¹*e.val*d ∈ stabilizer (Deck Γ) A := by
            change (d⁻¹*e.val*d) • A = A
            rw [mul_smul,mul_smul,hMove,he,←hMove,inv_smul_smul]
          exact hStabA ▸ hk }
    refine Or.inr ⟨S,?_⟩
    intro K _ f k hAgreement
    let fA := f.comp (Subgroup.inclusion hStabA.le)
    have hVertex (x : CutTree.Vertex Γ cut) : ∃ e : Deck Γ, e • A = x := by
      rcases hOrbits x with h | ⟨e,he⟩
      · exact h
      · exact ⟨e*d,by rw [mul_smul,hMove,he]⟩
    have hCommon (e : Deck Γ) (heA : e • A = A) (heB : e • B = B) :
        fA ⟨e,heA⟩ * k =
          k * fA ⟨d⁻¹*e*d,by
            change (d⁻¹*e*d) • A = A
            rw [mul_smul,mul_smul,hMove,heB,←hMove,inv_smul_smul]⟩ := by
      let z : FN.wallStabilizer a := ⟨e,hWall ▸ ⟨heA,heB⟩⟩
      have h := hAgreement z
      calc
        _ = k*(k⁻¹*f (edgeToLeft D z)*k) := by change f (edgeToLeft D z)*k = _; group
        _ = _ := congrArg (k*·) h
    obtain ⟨F,hFd,hFA⟩ := CutTree.tree_action_one_vertex_HNN_extension
      hT hAct A B hAB d hMove hVertex hEdges hNoInv fA k hCommon
    have hF (v : FN.componentStabilizer a D.left) : F v.val = f v :=
      hFA ⟨v.val,hStabA.symm ▸ v.property⟩
    refine ⟨F,⟨hFd,hF⟩,?_⟩
    intro F' hF'
    let Q := F'.eqLocus F
    have hN : FN.componentStabilizer a D.left ≤ Q :=
      fun v hv => (hF'.2 ⟨v,hv⟩).trans (hF ⟨v,hv⟩).symm
    let C : Unit → CutTree.Vertex Γ cut := fun _ => A
    have hInj : Injective (CutTree.downstairsComponent Γ cut ∘ C) := fun _ _ _ => Subsingleton.elim _ _
    have hChamber (x : Unit) : CutTree.componentStabilizer Γ cut (C x) ≤ Q :=
      le_trans hStabA.le hN
    have hFull := CutTree.actual_cut_graph_deck_generated Γ cut hCut () C hInj
      (fun _ => ()) (fun _ => ()) (fun _ => d) (fun _ => 1)
      (fun _ => by
        change d • A ≠ A ∧
          L₀.val ⊆ frontier (CutTree.componentRegion Γ cut (d • A)) ∧
          L₀.val ⊆ frontier (CutTree.componentRegion Γ cut A)
        rw [hMove]
        exact ⟨hAB.ne',hLB,hLA⟩)
      Q hChamber (fun _ => hF'.1.trans hFd.symm)
    ext e
    change e ∈ Q
    rw [hFull]
    exact Subgroup.mem_top e

#print axioms actual_single_cuff_has_presentation

end WP.V5.Local.BorderedSource
