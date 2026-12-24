import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.GluedSurface

/-! Exact reformulation of the original zero-cost side identifications.
Tree edges are treated without choosing an orientation; folded leaves
retain their literal side-1/side-2 translation. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def TreeSideGlue (c : Code) (x y : RawPoint c) : Prop :=
  ∃ (v w : Vertex c) (j k : Fin 3) (r : ℝ), Paired c v j w k ∧
    x = (v,triangleSide j r) ∧
    y = (w,triangleSide k (vertexCentre c v j+vertexCentre c w k-r))

def FoldSideGlue (c : Code) (x y : RawPoint c) : Prop :=
  ∃ (v : Vertex c) (r : ℝ), IsLeaf c v ∧
    x=(v,triangleSide 1 r) ∧ y=(v,triangleSide 2 (-r))

theorem treeSideGlue_symm (c : Code) (x y : RawPoint c) :
    TreeSideGlue c x y ↔ TreeSideGlue c y x := by
  suffices h : ∀ x y, TreeSideGlue c x y → TreeSideGlue c y x from ⟨h x y,h y x⟩
  intro x y ⟨v,w,j,k,r,hp,hx,hy⟩
  refine ⟨w,v,k,j,vertexCentre c v j+vertexCentre c w k-r,?_,hy,?_⟩
  · exact hp.symm
  · convert hx using 2 <;> ring

theorem symmetric_gluePair_iff (c : Code) (x y : RawPoint c) :
    (GluePair c x y ∨ GluePair c y x) ↔
      TreeSideGlue c x y ∨ FoldSideGlue c x y ∨ FoldSideGlue c y x := by
  constructor
  · intro h
    rcases h with (⟨v,w,j,k,r,he,hx,hy⟩ | hf) | (⟨v,w,j,k,r,he,hx,hy⟩ | hf)
    · exact Or.inl ⟨v,w,j,k,r,Or.inl he,hx,hy⟩
    · exact Or.inr (Or.inl hf)
    · exact Or.inl ((treeSideGlue_symm c y x).mp ⟨v,w,j,k,r,Or.inl he,hx,hy⟩)
    · exact Or.inr (Or.inr hf)
  · intro h
    rcases h with ⟨v,w,j,k,r,hp,hx,hy⟩ | hf | hf
    · rcases hp with he | he
      · exact Or.inl (Or.inl ⟨v,w,j,k,r,he,hx,hy⟩)
      · right; left
        refine ⟨w,v,k,j,vertexCentre c v j+vertexCentre c w k-r,he,hy,?_⟩
        convert hx using 2 <;> ring
    · exact Or.inl (Or.inr hf)
    · exact Or.inr (Or.inr hf)

end WP.V5.Brownian.BC.CyclicReroot
