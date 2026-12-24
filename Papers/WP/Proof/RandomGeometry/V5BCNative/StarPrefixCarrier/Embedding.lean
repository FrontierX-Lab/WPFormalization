import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCarrier.Objects

/-! Actual injections of the common tagged carrier into BOTH old grafts.
ALL patch vertices/other children remain, and only the actual removed active
tail is excluded. Casts are literal equalities of the existing child codes. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarPrefixCarrier
open Common VertexRoot FirstCut HeadBlob
open WP.V5.Brownian.BC.Geometry

def childIn (g : GraftedData) (j : BlackPort g.patch) (c : Code) (hc : g.children j=c)
    (v : RealChildVertex c) : GraftVertex g := Sum.inr ⟨j,hc.symm ▸ v⟩

lemma childIn_injective (g : GraftedData) (j : BlackPort g.patch) (c : Code) (hc : g.children j=c) :
    Function.Injective (childIn g j c hc) := by
  cases hc
  intro a b he
  exact sigma_mk_injective (β := fun k : BlackPort g.patch => RealChildVertex (g.children k)) (Sum.inr.inj he)

def portTag (g : GraftedData) : GraftVertex g → Option (BlackPort g.patch) :=
  Sum.elim (fun _ => none) (fun v => some v.1)

def embed (d : InfiniteStarSeed) (c : Code) (a : List Bool) : Carrier d c a → GraftVertex (starData d c)
  | .inl i => Sum.inl i
  | .inr (.inl ⟨j,v⟩) => childIn _ j.val _ (childrenFamily_other d c j) v
  | .inr (.inr v) => childIn _ d.2.2.1 c (childrenFamily_active d c) v.val

lemma embed_injective (d : InfiniteStarSeed) (c : Code) (a : List Bool) : Function.Injective (embed d c a) := by
  intro x y he
  rcases x with i | ⟨j,v⟩ | v
  · rcases y with l | ⟨k,u⟩ | u
    · exact congrArg Sum.inl (Sum.inl.inj he)
    · have ht := congrArg (portTag (starData d c)) he
      cases ht
    · have ht := congrArg (portTag (starData d c)) he
      cases ht
  · rcases y with l | ⟨k,u⟩ | u
    · have ht := congrArg (portTag (starData d c)) he
      cases ht
    · have ht := congrArg (portTag (starData d c)) he
      change some j.val=some k.val at ht
      have hj : j=k := Subtype.ext (Option.some.inj ht)
      subst k
      have hv := childIn_injective (starData d c) j.val (finiteChildCode (d.2.2.2.1 j)) (childrenFamily_other d c j) he
      subst u
      rfl
    · have ht := congrArg (portTag (starData d c)) he
      change some j.val=some d.2.2.1 at ht
      exact False.elim (j.property (Option.some.inj ht))
  · rcases y with l | ⟨k,u⟩ | u
    · have ht := congrArg (portTag (starData d c)) he
      cases ht
    · have ht := congrArg (portTag (starData d c)) he
      change some d.2.2.1=some k.val at ht
      exact False.elim (k.property (Option.some.inj ht).symm)
    · have hv := childIn_injective (starData d c) d.2.2.1 c (childrenFamily_active d c) he
      have hv' : v=u := Subtype.ext hv
      cases hv'
      rfl

end WP.V5.Brownian.BC.StarPrefixCarrier
