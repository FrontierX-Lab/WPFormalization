import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixRawGeometry.Chains

/-! The complete common prefix with BOTH artificial incoming roots removed.
The same stored Bool/tree/angle objects are retained, at arbitrary depth. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarPrefixCarrier
open Common VertexRoot FirstCut HeadBlob
open WP.V5.Brownian.BC.Geometry

abbrev ChildRegion (c : Code) (a : List Bool) := {v : RealChildVertex c // ¬Below c a v.val}

def childEquiv (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T) :
    ChildRegion (.inl t) (spinePath w h) ≃ ChildRegion (.inr w) (spinePath w h) where
  toFun v :=
    let z : OutsideVertices (.inl t) (spinePath w h) := ⟨v.val.val,v.property⟩
    let q := graftOutsideEquiv w t h T ht z
    ⟨⟨q.val,v.val.property⟩,q.property⟩
  invFun v :=
    let z : OutsideVertices (.inr w) (spinePath w h) := ⟨v.val.val,v.property⟩
    let q := (graftOutsideEquiv w t h T ht).symm z
    ⟨⟨q.val,v.val.property⟩,q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma childEquiv_address (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T)
    (v : ChildRegion (.inl t) (spinePath w h)) :
    (childEquiv w t h T ht v).val.val.val=v.val.val.val := rfl

lemma childEquiv_data (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T)
    (v : ChildRegion (.inl t) (spinePath w h)) :
    vertexAngles (.inl t) v.val.val=vertexAngles (.inr w) (childEquiv w t h T ht v).val.val ∧
      ∀ j : Fin 3,vertexCentre (.inl t) v.val.val j=
        vertexCentre (.inr w) (childEquiv w t h T ht v).val.val j := by
  let z : OutsideVertices (.inl t) (spinePath w h) := ⟨v.val.val,v.property⟩
  exact ⟨(graftOutsideEquiv_data w t h T ht z).1,
    PrefixRawGeometry.actual_outside_centres w t h T ht z⟩

lemma childEquiv_lambdas (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T)
    (v : ChildRegion (.inl t) (spinePath w h)) (j : Fin 3) :
    vertexLambdas (.inl t) v.val.val j=vertexLambdas (.inr w) (childEquiv w t h T ht v).val.val j := by
  let z : OutsideVertices (.inl t) (spinePath w h) := ⟨v.val.val,v.property⟩
  exact congrFun (graftOutsideEquiv_lambdas w t h T ht z) j

end WP.V5.Brownian.BC.StarPrefixCarrier
