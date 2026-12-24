import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFiniteCompletion.Chains

/-! Literal vertex tags: original patch index, or original black port and
stored child address. These retain the actual decomposition, not a decoder. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarAddressCompletion
open Common VertexRoot FirstCut HeadBlob StarPrefixCarrier StarPrefixGluing
open WP.V5.Brownian.BC.Geometry

abbrev VertexAddress (p : PatchShape) := InteriorIndex p ⊕ (BlackPort p × Option (List Bool))

def vertexAddress (g : GraftedData) : GraftVertex g → VertexAddress g.patch :=
  Sum.elim Sum.inl (fun v => Sum.inr (v.1,v.2.val.val))

lemma vertexAddress_childIn (g : GraftedData) (j : BlackPort g.patch) (c : Code)
    (hc : g.children j=c) (v : RealChildVertex c) :
    vertexAddress g (childIn g j c hc v)=Sum.inr (j,v.val.val) := by cases hc;rfl

lemma vertexAddress_injective (g : GraftedData) : Function.Injective (vertexAddress g) := by
  intro v u he
  cases v with
  | inl i => cases u with
    | inl j => exact congrArg Sum.inl (Sum.inl.inj he)
    | inr w => cases he
  | inr v => cases u with
    | inl i => cases he
    | inr u =>
      have hp := Prod.mk.inj (Sum.inr.inj he)
      obtain ⟨j,v⟩ := v
      obtain ⟨k,u⟩ := u
      dsimp only at hp
      obtain ⟨rfl,ha⟩ := hp
      have hu : v=u := Subtype.ext (Subtype.ext ha)
      subst u
      rfl

def localChildLabel (g : GraftedData) : GraftVertex g → ℝ :=
  Sum.elim (fun _ => 0) (fun v => incomingLabel (g.children v.1) v.2.val)

lemma localChildLabel_childIn (g : GraftedData) (j : BlackPort g.patch) (c : Code)
    (hc : g.children j=c) (v : RealChildVertex c) :
    localChildLabel g (childIn g j c hc v)=incomingLabel c v.val := by cases hc;rfl

lemma childEquiv_label (w : Spine 0) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h w.val) T)
    (v : ChildRegion (.inl t) (spinePath w h)) :
    incomingLabel (.inl t) v.val.val=
      incomingLabel (.inr w) (childEquiv w t h T ht v).val.val := by
  let z : OutsideVertices (.inl t) (spinePath w h) := ⟨v.val.val,v.property⟩
  exact (graftOutsideEquiv_data w t h T ht z).2

lemma actual_common_label (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)
    (v : Carrier d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) :
    localChildLabel (starData d (finiteChildCode t)) (embed _ _ _ v)=
      localChildLabel (infiniteGraftedData d) (embed _ _ _ (carrierEquiv d t h T ht v)) := by
  rcases v with i | ⟨j,u⟩ | v
  · rfl
  · change localChildLabel (starData d (finiteChildCode t))
      (childIn _ j.val _ (childrenFamily_other d (finiteChildCode t) j) u)=
      localChildLabel (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ j.val _ (childrenFamily_other d (infiniteChildCode d.2.2.2.2) j) u)
    erw [localChildLabel_childIn,localChildLabel_childIn]
  · change localChildLabel (starData d (finiteChildCode t))
      (childIn _ d.2.2.1 _ (childrenFamily_active d (finiteChildCode t)) v.val)=
      localChildLabel (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ d.2.2.1 _ (childrenFamily_active d (infiniteChildCode d.2.2.2.2))
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht v).val)
    erw [localChildLabel_childIn,localChildLabel_childIn]
    exact childEquiv_label (halfSpineGeometry d.2.2.2.2) t h T ht v

lemma actual_common_address (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)
    (v : Carrier d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) :
    vertexAddress (starData d (finiteChildCode t)) (embed _ _ _ v)=
      vertexAddress (infiniteGraftedData d) (embed _ _ _ (carrierEquiv d t h T ht v)) := by
  rcases v with i | ⟨j,u⟩ | v
  · rfl
  · change vertexAddress (starData d (finiteChildCode t))
      (childIn _ j.val _ (childrenFamily_other d (finiteChildCode t) j) u)=
      vertexAddress (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ j.val _ (childrenFamily_other d (infiniteChildCode d.2.2.2.2) j) u)
    erw [vertexAddress_childIn,vertexAddress_childIn]
  · change vertexAddress (starData d (finiteChildCode t))
      (childIn _ d.2.2.1 _ (childrenFamily_active d (finiteChildCode t)) v.val)=
      vertexAddress (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ d.2.2.1 _ (childrenFamily_active d (infiniteChildCode d.2.2.2.2))
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht v).val)
    erw [vertexAddress_childIn,vertexAddress_childIn]
    rfl

end WP.V5.Brownian.BC.StarAddressCompletion
