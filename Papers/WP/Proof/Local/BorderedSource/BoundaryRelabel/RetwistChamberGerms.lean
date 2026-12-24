import Papers.WP.Proof.Local.CutTree.WallGerms
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphSeamIncidence

/-! Every point of the original sewn plane has a neighborhood covered by
at most two physical closed piece translates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

/-- Away from the cut one closed chamber gives the full germ; on the cut
the incident closed chambers give the full germ, with the wall included. -/
theorem exists_two_closed_chambers_mem_nhds (Γ : SurfaceGroup) {r : ℕ}
    (cut : Fin r → PSLAxis Γ) (hs : IsSimpleCut Γ cut) (z : ℍ) :
    ∃ a b : Vertex Γ cut,
      closure (componentRegion Γ cut a) ∪ closure (componentRegion Γ cut b) ∈ 𝓝 z := by
  by_cases hz : z ∈ cutOpen Γ cut
  · let a := ConnectedComponents.mk (⟨z,hz⟩ : CutPoint Γ cut)
    have hzA : z ∈ componentRegion Γ cut a := ⟨hz,rfl⟩
    have hU := (componentRegion_isOpen Γ cut a).mem_nhds hzA
    exact ⟨a,a,mem_of_superset hU (subset_closure.trans subset_union_left)⟩
  · obtain ⟨L,hL⟩ : ∃ L : LiftedWall Γ cut, z ∈ L.val := by
      obtain ⟨L,hL⟩ := not_forall.mp (fun h => hz ((mem_cutOpen_iff_wallValue Γ cut z).mpr h))
      exact ⟨L,(wallValue_eq_zero_iff Γ cut L z).mp (not_not.mp hL)⟩
    obtain ⟨a,b,_,_,_,hA,_,hU⟩ := wall_two_chambers Γ cut hs L
    obtain ⟨U,hUO,hzU,hUSub⟩ := hU z hL
    refine ⟨a,b,mem_of_superset (hUO.mem_nhds hzU) ?_⟩
    exact hUSub.trans (union_subset
      (union_subset (hA.trans (frontier_subset_closure.trans subset_union_left))
        (subset_closure.trans subset_union_left))
      (subset_closure.trans subset_union_right))

#print axioms exists_two_closed_chambers_mem_nhds

end WP.V5.Local.CutTree

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.CutTree GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

/-- Both closed germs are translates by the literal original graph group.
The chamber and winding data remain those of the original named cut. -/
theorem actual_prescribed_two_closed_piece_germs
    (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
    (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hs : IsSimpleCut Γ cut) (root : Fin D.components) (z : ℍ) :
    ∃ (a b : Fin D.components) (g k : GraphSeam.generated (F.nativeAlgebra q)),
      (Homeomorph.smul g.val) '' closure ((F.nativeGeometry q).interior a) ∪
        (Homeomorph.smul k.val) '' closure ((F.nativeGeometry q).interior b) ∈ 𝓝 z := by
  have hTile (c : Vertex Γ cut) :
      ∃ (a : Fin D.components) (g : GraphSeam.generated (F.nativeAlgebra q)),
        (Homeomorph.smul g.val) '' closure ((F.nativeGeometry q).interior a) =
          closure (componentRegion Γ cut c) := by
    obtain ⟨a,g,k,hk,hg⟩ := F.exists_translate_prescribed_chamber_of_child_atlas q Γ cut
      hDeck hConnect hAxes (original_childCuffAtlas (ρ := ρ)) root c
    let g' : GraphSeam.generated (F.nativeAlgebra q) := ⟨g,hDeck ▸ g.property⟩
    let E : ℍ ≃ₜ ℍ := Homeomorph.smul (g : PSL2)
    refine ⟨a,g',?_⟩
    change E '' closure (placedInterior (ρ := ρ) q a) = closure (componentRegion Γ cut c)
    rw [E.image_closure,← hk,← hg]
    exact congrArg closure (componentRegion_move Γ cut g k).symm
  obtain ⟨c,d,hcd⟩ := exists_two_closed_chambers_mem_nhds Γ cut hs z
  obtain ⟨a,g,hga⟩ := hTile c
  obtain ⟨b,k,hkb⟩ := hTile d
  exact ⟨a,b,g,k,hga.symm ▸ hkb.symm ▸ hcd⟩

#print axioms actual_prescribed_two_closed_piece_germs

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
