import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RetwistChamberGerms
import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphChamberOrbits

/-! Local germs of original physical chambers in the supplied-reference graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.CutTree GraphSeam

variable {n r : ℕ} {D : MulticurveCutData n r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {P : ∀ c, WP.V5.Local.FN.PeripheralSystem (R c).val (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths x.val c)} {τ : Fin r → ℝ}

/-- Both closed germs are translates by the literal original graph group.
The chamber and winding data remain those of the original named cut. -/
theorem actual_prescribed_two_closed_piece_germs
    (F : ReferencePantsGraphFrames D x P ρ τ) (q : Fin D.components → PSL2)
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
      hDeck hConnect hAxes (actual_childCuffAtlas (ρ := ρ)) root c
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

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
