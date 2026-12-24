import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteChainCompletion.Chain

/-! Literal complete-prefix regions for an ARBITRARY REAL terminal tree.
Saved side trees of arbitrary depth are kept whole, unlike depth-bounded balls. -/
noncomputable section
namespace WP.V5.Brownian.BC.PrefixRawGeometry
open Common VertexRoot FirstCut HeadBlob RootForestEdges
open WP.V5.Brownian.BC.Geometry

abbrev OutsideRaw (c : Code) (a : List Bool) := OutsideVertices c a × Triangle

def rawEquiv (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T) :
    OutsideRaw (.inl t) (spinePath w h) ≃ OutsideRaw (.inr w) (spinePath w h) :=
  (graftOutsideEquiv w t h T ht).prodCongr (Equiv.refl Triangle)

def rawInclusion (c : Code) (a : List Bool) : OutsideRaw c a → RawPoint c :=
  fun x => (x.1.val,x.2)

lemma actual_outside_centres (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T)
    (v : OutsideVertices (.inl t) (spinePath w h)) (j : Fin 3) :
    vertexCentre (.inl t) v.val j=
      vertexCentre (.inr w) (graftOutsideEquiv w t h T ht v).val j := by
  have ha := (graftOutsideEquiv_data w t h T ht v).1
  have hL := graftOutsideEquiv_lambdas w t h T ht v
  simp only [vertexCentre,ha,hL]

lemma actual_outside_paired (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T)
    (v u : OutsideVertices (.inl t) (spinePath w h)) (j k : Fin 3) :
    Paired (.inl t) v.val j u.val k ↔
      Paired (.inr w) (graftOutsideEquiv w t h T ht v).val j (graftOutsideEquiv w t h T ht u).val k :=
  paired_address_congr _ _ _ _ _ _ rfl rfl j k

lemma actual_outside_leaf (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T)
    (v : OutsideVertices (.inl t) (spinePath w h)) :
    IsLeaf (.inl t) v.val ↔ IsLeaf (.inr w) (graftOutsideEquiv w t h T ht v).val := by
  unfold IsLeaf
  rw [(graftOutsideEquiv_data w t h T ht v).1]

lemma actual_outside_vertex_equality (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T)
    (v u : OutsideVertices (.inl t) (spinePath w h)) :
    v.val=u.val ↔ (graftOutsideEquiv w t h T ht v).val=(graftOutsideEquiv w t h T ht u).val := by
  constructor
  · intro he
    exact congrArg (fun a => (graftOutsideEquiv w t h T ht a).val) (Subtype.ext he)
  · intro he
    exact congrArg Subtype.val ((graftOutsideEquiv w t h T ht).injective (Subtype.ext he))

end WP.V5.Brownian.BC.PrefixRawGeometry
