import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout

/-! The two named original cuff sides are the complete two germs at every
point of their lifted geodesic. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

/-- The original two named physical components and the wall cover a
neighborhood of every point of the actual original simple cuff lift. -/
theorem actual_simple_cuff_named_side_germ {Γ : SurfaceGroup} {a : PSLAxis Γ}
    (D : CutSides a) (hSimple : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (x : ℍ) (hx : x ∈ FN.axisWall a) :
    ∃ U : Set ℍ, IsOpen U ∧ x ∈ U ∧
      U ⊆ FN.axisWall a ∪ FN.componentRegion a D.left ∪ FN.componentRegion a D.right := by
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let H := actualSingleCutComponentEquiv Γ a
  let A := H D.left
  let B := H D.right
  have hA : CutTree.componentRegion Γ cut A = FN.componentRegion a D.left :=
    actualSingleCutComponentEquiv_region Γ a D.left
  have hB : CutTree.componentRegion Γ cut B = FN.componentRegion a D.right :=
    actualSingleCutComponentEquiv_region Γ a D.right
  have hCut : CutTree.IsSimpleCut Γ cut := ⟨fun _ => hSimple, fun i j hij =>
    (hij (Subsingleton.elim _ _)).elim⟩
  let W := CutTree.originalLiftedWall Γ cut 0 1
  have hW : W.val = FN.axisWall a := by
    change (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range a.axis = range a.axis
    simp only [Subgroup.coe_one, one_smul, image_id']
  obtain ⟨c, d, hcd, _, _, _, _, hGerm⟩ := CutTree.wall_two_chambers Γ cut hCut W
  obtain ⟨U, hU, hxU, hUAll⟩ := hGerm x (hW.symm ▸ hx)
  have hxA : x ∈ closure (CutTree.componentRegion Γ cut A) :=
    frontier_subset_closure (hA.symm ▸ D.leftFrontier hx)
  have hxB : x ∈ closure (CutTree.componentRegion Γ cut B) :=
    frontier_subset_closure (hB.symm ▸ D.rightFrontier hx)
  have hDetermine (V : CutTree.Vertex Γ cut) (hV : x ∈ closure (CutTree.componentRegion Γ cut V)) :
      V = c ∨ V = d := by
    obtain ⟨y, hyU, hyV⟩ := mem_closure_iff_nhds.mp hV _ (hU.mem_nhds hxU)
    rcases hUAll hyU with (hy | hy) | hy
    · exact (((CutTree.mem_cutOpen_iff_wallValue Γ cut y).mp hyV.1 W)
        ((CutTree.wallValue_eq_zero_iff Γ cut W y).mpr hy)).elim
    · exact Or.inl (hyV.2.symm.trans hy.2)
    · exact Or.inr (hyV.2.symm.trans hy.2)
  have hAB : A ≠ B := by
    obtain ⟨_, hAdj, _, _, _, _, _⟩ := actual_single_cuff_tree_readout Γ a D hSimple
    exact hAdj.ne
  have hPair : (A = c ∧ B = d) ∨ (A = d ∧ B = c) := by
    rcases hDetermine A hxA with hAC | hAD <;> rcases hDetermine B hxB with hBC | hBD
    · exact (hAB (hAC.trans hBC.symm)).elim
    · exact Or.inl ⟨hAC, hBD⟩
    · exact Or.inr ⟨hAD, hBC⟩
    · exact (hAB (hAD.trans hBD.symm)).elim
  refine ⟨U, hU, hxU, fun z hz => ?_⟩
  rcases hUAll hz with (hz | hz) | hz
  · exact Or.inl (Or.inl (hW ▸ hz))
  · rcases hPair with ⟨hAc, _⟩ | ⟨_, hBc⟩
    · exact Or.inl (Or.inr (hA ▸ hAc.symm ▸ hz))
    · exact Or.inr (hB ▸ hBc.symm ▸ hz)
  · rcases hPair with ⟨_, hBd⟩ | ⟨hAd, _⟩
    · exact Or.inr (hB ▸ hBd.symm ▸ hz)
    · exact Or.inl (Or.inr (hA ▸ hAd.symm ▸ hz))

end WP.V5.Local.BorderedSource
