import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestGeometry.GlueNormal
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestLocalData.Centres

/-! Actual zero-cost gluings, in both directions, with the SAME local
triangle point; no rotation or artificial normalization is introduced. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestGeometry
open Common VertexRoot RootForestEdges
open WP.V5.Brownian.BC.Geometry CyclicReroot

def rawEquiv (c : Code) (g : GraftedData) (e : Vertex c ≃ GraftVertex g) :
    RawPoint c ≃ GraftRawPoint g := e.prodCongr (Equiv.refl Triangle)

section Diagram
variable (c : Code) (g : GraftedData) (e : Vertex c ≃ GraftVertex g)
  (hLeaf : ∀ v,IsLeaf c v ↔ graftLeaf g (e v))
  (hPair : ∀ v w j k,Paired c v j w k ↔ graftPaired g (e v) j (e w) k)
  (hCentre : ∀ v j,graftCentre g (e v) j=vertexCentre c v j)

include hPair hCentre in
lemma diagram_tree_glue (x y : RawPoint c) :
    graftTreeGlue g (rawEquiv c g e x) (rawEquiv c g e y) ↔ TreeSideGlue c x y := by
  constructor
  · rintro ⟨v',w',j,k,s,hp,hx,hy⟩
    obtain ⟨v,rfl⟩ := e.surjective v'
    obtain ⟨w,rfl⟩ := e.surjective w'
    rw [hCentre v j,hCentre w k] at hy
    exact ⟨v,w,j,k,s,(hPair v w j k).mpr hp,
      (rawEquiv c g e).injective hx,(rawEquiv c g e).injective hy⟩
  · rintro ⟨v,w,j,k,s,hp,rfl,rfl⟩
    refine ⟨e v,e w,j,k,s,(hPair v w j k).mp hp,rfl,?_⟩
    rw [hCentre v j,hCentre w k]
    rfl

include hLeaf in
lemma diagram_fold_glue (x y : RawPoint c) :
    graftFoldGlue g (rawEquiv c g e x) (rawEquiv c g e y) ↔ FoldSideGlue c x y := by
  constructor
  · rintro ⟨v',s,hv,hx,hy⟩
    obtain ⟨v,rfl⟩ := e.surjective v'
    exact ⟨v,s,(hLeaf v).mpr hv,(rawEquiv c g e).injective hx,(rawEquiv c g e).injective hy⟩
  · rintro ⟨v,s,hv,rfl,rfl⟩
    exact ⟨e v,s,(hLeaf v).mp hv,rfl,rfl⟩

include hLeaf hPair hCentre in
lemma diagram_symmetric_glue (x y : RawPoint c) :
    (graftedGluePair g (rawEquiv c g e x) (rawEquiv c g e y) ∨
      graftedGluePair g (rawEquiv c g e y) (rawEquiv c g e x)) ↔
      (GluePair c x y ∨ GluePair c y x) := by
  rw [symmetric_graft_glue_iff g (rawEquiv c g e x) (rawEquiv c g e y),
    symmetric_gluePair_iff c x y,diagram_tree_glue c g e hPair hCentre,
    diagram_fold_glue c g e hLeaf,diagram_fold_glue c g e hLeaf]

end Diagram
end WP.V5.Brownian.BC.RootForestGeometry
