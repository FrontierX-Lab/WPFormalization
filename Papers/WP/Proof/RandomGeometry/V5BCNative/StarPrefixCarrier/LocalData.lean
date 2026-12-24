import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCarrier.Region

/-! ALL local lambdas, centres and leaf types for both genuine star carriers.
Only the active REAL child is replaced; no global root offset is discarded. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarPrefixCarrier
open Common VertexRoot FirstCut HeadBlob RootForestGeometry
open WP.V5.Brownian.BC.Geometry

def graftLambdas (g : GraftedData) : GraftVertex g → LambdaTriple :=
  Sum.elim (fun i => vertexLambdas (VertexRoot.patchCode g) (patchVertex g i))
    (fun q => fun k => incomingLambda (VertexRoot.patchCode g) (blackStub g q.1)*
      vertexLambdas (g.children q.1) q.2.val k)

lemma centre_childIn (g : GraftedData) (j : BlackPort g.patch) (c : Code) (hc : g.children j=c)
    (v : RealChildVertex c) (k : Fin 3) :
    graftCentre g (childIn g j c hc v) k=vertexCentre c v.val k := by cases hc;rfl

lemma leaf_childIn (g : GraftedData) (j : BlackPort g.patch) (c : Code) (hc : g.children j=c)
    (v : RealChildVertex c) : graftLeaf g (childIn g j c hc v) ↔ IsLeaf c v.val := by cases hc;rfl

lemma lambdas_childIn (g : GraftedData) (j : BlackPort g.patch) (c : Code) (hc : g.children j=c)
    (v : RealChildVertex c) (k : Fin 3) :
    graftLambdas g (childIn g j c hc v) k=
      incomingLambda (VertexRoot.patchCode g) (blackStub g j)*vertexLambdas c v.val k := by cases hc;rfl

section Prefix
variable (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
  (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)

lemma actual_common_centres
    (v : Carrier d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (k : Fin 3) :
    graftCentre (starData d (finiteChildCode t)) (embed _ _ _ v) k=
      graftCentre (infiniteGraftedData d)
        (embed _ _ _ (carrierEquiv d t h T ht v)) k := by
  rcases v with i | ⟨j,u⟩ | v
  · rfl
  · change graftCentre (starData d (finiteChildCode t))
      (childIn _ j.val _ (childrenFamily_other d (finiteChildCode t) j) u) k=
      graftCentre (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ j.val _ (childrenFamily_other d (infiniteChildCode d.2.2.2.2) j) u) k
    erw [centre_childIn,centre_childIn]
  · change graftCentre (starData d (finiteChildCode t))
      (childIn _ d.2.2.1 _ (childrenFamily_active d (finiteChildCode t)) v.val) k=
      graftCentre (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ d.2.2.1 _ (childrenFamily_active d (infiniteChildCode d.2.2.2.2))
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht v).val) k
    erw [centre_childIn,centre_childIn]
    exact (childEquiv_data (halfSpineGeometry d.2.2.2.2) t h T ht v).2 k

lemma actual_common_leaf
    (v : Carrier d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) :
    graftLeaf (starData d (finiteChildCode t)) (embed _ _ _ v) ↔
      graftLeaf (infiniteGraftedData d)
        (embed _ _ _ (carrierEquiv d t h T ht v)) := by
  rcases v with i | ⟨j,u⟩ | v
  · rfl
  · change graftLeaf (starData d (finiteChildCode t))
      (childIn _ j.val _ (childrenFamily_other d (finiteChildCode t) j) u) ↔
      graftLeaf (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ j.val _ (childrenFamily_other d (infiniteChildCode d.2.2.2.2) j) u)
    erw [leaf_childIn,leaf_childIn]
  · change graftLeaf (starData d (finiteChildCode t))
      (childIn _ d.2.2.1 _ (childrenFamily_active d (finiteChildCode t)) v.val) ↔
      graftLeaf (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ d.2.2.1 _ (childrenFamily_active d (infiniteChildCode d.2.2.2.2))
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht v).val)
    erw [leaf_childIn,leaf_childIn]
    unfold IsLeaf
    erw [(childEquiv_data (halfSpineGeometry d.2.2.2.2) t h T ht v).1]
    rfl

lemma actual_common_lambdas
    (v : Carrier d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (k : Fin 3) :
    graftLambdas (starData d (finiteChildCode t)) (embed _ _ _ v) k=
      graftLambdas (infiniteGraftedData d)
        (embed _ _ _ (carrierEquiv d t h T ht v)) k := by
  rcases v with i | ⟨j,u⟩ | v
  · rfl
  · change graftLambdas (starData d (finiteChildCode t))
      (childIn _ j.val _ (childrenFamily_other d (finiteChildCode t) j) u) k=
      graftLambdas (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ j.val _ (childrenFamily_other d (infiniteChildCode d.2.2.2.2) j) u) k
    erw [lambdas_childIn,lambdas_childIn]
    rfl
  · change graftLambdas (starData d (finiteChildCode t))
      (childIn _ d.2.2.1 _ (childrenFamily_active d (finiteChildCode t)) v.val) k=
      graftLambdas (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ d.2.2.1 _ (childrenFamily_active d (infiniteChildCode d.2.2.2.2))
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht v).val) k
    erw [lambdas_childIn,lambdas_childIn]
    exact congrArg (fun L : ℝ => incomingLambda (VertexRoot.patchCode (starData d (finiteChildCode t)))
      (blackStub (starData d (finiteChildCode t)) d.2.2.1)*L)
      (childEquiv_lambdas (halfSpineGeometry d.2.2.2.2) t h T ht v k)

end Prefix
end WP.V5.Brownian.BC.StarPrefixCarrier
