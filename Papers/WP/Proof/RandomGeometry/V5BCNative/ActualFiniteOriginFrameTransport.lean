import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootGraft
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginCornerFrames

/-! The exactly paired corner frames, transported to the original finite
code's own atlas without any change of root or lambda gauge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot CyclicReroot RootForestEdges RootForestGeometry GraftDeterministic
open GraftRealizationProposal StarPrefixCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

private theorem code_atlas_paired_match {c : Code} (D : DevelopingAtlas c)
    (v w : Vertex c) (j k : Fin 3) (s : ℝ) (h : Paired c v j w k) :
    D.chart v • sidePoint j s =
      D.chart w • sidePoint k (vertexCentre c v j + vertexCentre c w k - s) := by
  rcases h with h | h
  · exact D.edge_match _ _ _ _ _ h
  · have he := D.edge_match w v k j (vertexCentre c v j + vertexCentre c w k - s) h
    rw [show vertexCentre c w k + vertexCentre c v j -
      (vertexCentre c v j + vertexCentre c w k - s) = s by ring] at he
    exact he.symm

private def finiteRootGraftAtlas (t : FiniteTree) (D : DevelopingAtlas (.inl t)) :
    GraftDevelopingAtlas (finiteRootGraft t) where
  chart v := D.chart ((finiteRootGraftVertexEquiv t).symm v)
  root_chart := by
    rw [←finiteRootGraftVertexEquiv_root t,(finiteRootGraftVertexEquiv t).symm_apply_apply,
      D.root_chart]
  edge_match v w j k s h := by
    let e := finiteRootGraftVertexEquiv t
    obtain ⟨v,rfl⟩ := e.surjective v
    obtain ⟨w,rfl⟩ := e.surjective w
    change D.chart (e.symm (e v)) • sidePoint j s = D.chart (e.symm (e w)) •
      sidePoint k (graftCentre (finiteRootGraft t) (e v) j +
        graftCentre (finiteRootGraft t) (e w) k - s)
    rw [e.symm_apply_apply,e.symm_apply_apply,finite_root_graft_centre,finite_root_graft_centre]
    exact code_atlas_paired_match D v w j k s ((finite_root_graft_paired t v w j k).mpr h)

private theorem finite_root_graft_lambdas (t : FiniteTree) (v : Vertex (.inl t)) :
    graftLambdas (finiteRootGraft t) (finiteRootGraftVertexEquiv t v) =
      vertexLambdas (.inl t) v := by
  unfold finiteRootGraftVertexEquiv
  dsimp only [Equiv.coe_fn_mk]
  split_ifs with hv
  · have hr : v = rootVertex (.inl t) := Subtype.ext hv
    rw [hr]
    rfl
  · funext j
    change Real.exp (0 / 2) * vertexLambdas (.inl t) v j = _
    simp

/-- The true original piece frame for the raw origin horocycle at one
of its ideal vertices. -/
def finiteRawOriginCornerFrame {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (v : Vertex (.inl t)) (j : Fin 3) : PSL2 :=
  D.chart v * rawOriginCornerFrame (vertexLambdas (.inl t) v) j

private theorem finite_raw_origin_corner_frame_eq {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (v : Vertex (.inl t)) (j : Fin 3) :
    graftRawOriginCornerFrame (finiteRootGraftAtlas t D) (finiteRootGraftVertexEquiv t v) j =
      finiteRawOriginCornerFrame D v j := by
  unfold finiteRawOriginCornerFrame graftRawOriginCornerFrame finiteRootGraftAtlas
  dsimp only
  rw [Equiv.symm_apply_apply,finite_root_graft_lambdas]

theorem finiteRawOriginCornerFrame_seam (t : StrictFiniteTree 0)
    (D : DevelopingAtlas (.inl t.val)) (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (h : Paired (.inl t.val) v j w k) :
    (finiteRawOriginCornerFrame D v j)⁻¹ * finiteRawOriginCornerFrame D w (k+1) =
      originHorizontalTranslation (-rawOriginCornerWidth (vertexLambdas (.inl t.val) w) (k+1)) ∧
    (finiteRawOriginCornerFrame D v (j+1))⁻¹ * finiteRawOriginCornerFrame D w k =
      originHorizontalTranslation (rawOriginCornerWidth (vertexLambdas (.inl t.val) v) (j+1)) := by
  let E := finiteRootGraftVertexEquiv t.val
  have hx := graftRawOriginCornerFrame_seam (finiteRootGraftAtlas t.val D)
    (finite_root_graft_valid_patch t.val) (finite_root_graft_valid_children t)
    (E v) (E w) j k ((finite_root_graft_paired t.val v w j k).mp h)
  simpa only [E,finite_raw_origin_corner_frame_eq,finite_root_graft_lambdas] using hx

theorem finiteRawOriginCornerFrame_leaf (t : StrictFiniteTree 0)
    (D : DevelopingAtlas (.inl t.val)) (v : Vertex (.inl t.val)) (h : IsLeaf (.inl t.val) v) :
    (finiteRawOriginCornerFrame D v 1)⁻¹ * foldGenerator D v * finiteRawOriginCornerFrame D v 0 =
      originHorizontalTranslation (-rawOriginCornerWidth (vertexLambdas (.inl t.val) v) 0) := by
  let E := finiteRootGraftVertexEquiv t.val
  have hx := graftRawOriginCornerFrame_leaf (finiteRootGraftAtlas t.val D)
    (finite_root_graft_valid_patch t.val) (finite_root_graft_valid_children t)
    (E v) ((finite_root_graft_leaf t.val v).mpr h)
  have he : graftFoldGenerator (finiteRootGraftAtlas t.val D) (E v) = foldGenerator D v := by
    unfold graftFoldGenerator foldGenerator finiteRootGraftAtlas
    dsimp only
    simp only [E,Equiv.symm_apply_apply]
  rw [he] at hx
  simpa only [E,finite_raw_origin_corner_frame_eq,finite_root_graft_lambdas] using hx

end WP.V5.Brownian.BC.FiniteForestGeometry
