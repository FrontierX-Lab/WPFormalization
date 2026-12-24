import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCarrier.Embedding

/-! The ACTUAL removed region is the active child index plus its stored
address-prefix cone. The common region is not defined as the embedding range. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarPrefixCarrier
open Common VertexRoot FirstCut HeadBlob
open WP.V5.Brownian.BC.Geometry

def ActiveBelow (d : InfiniteStarSeed) (c : Code) (a : List Bool)
    (v : GraftVertex (starData d c)) : Prop :=
  ∃ u : RealChildVertex c,v=childIn (starData d c) d.2.2.1 c (childrenFamily_active d c) u ∧ Below c a u.val

lemma ActiveBelow_active_iff (d : InfiniteStarSeed) (c : Code) (a : List Bool) (v : RealChildVertex c) :
    ActiveBelow d c a (childIn (starData d c) d.2.2.1 c (childrenFamily_active d c) v) ↔ Below c a v.val := by
  constructor
  · rintro ⟨u,he,hu⟩
    have hv := childIn_injective (starData d c) d.2.2.1 c (childrenFamily_active d c) he
    exact hv.symm ▸ hu
  · intro hv
    exact ⟨v,rfl,hv⟩

lemma ActiveBelow_root_false (d : InfiniteStarSeed) (c : Code) (a : List Bool) (i : InteriorIndex d.1) :
    ¬ActiveBelow d c a (Sum.inl i) := by
  rintro ⟨u,he,_⟩
  have ht := congrArg (portTag (starData d c)) he
  cases ht

lemma ActiveBelow_other_false (d : InfiniteStarSeed) (c : Code) (a : List Bool)
    (j : OtherPort d.1 d.2.2.1) (v : RealChildVertex (finiteChildCode (d.2.2.2.1 j))) :
    ¬ActiveBelow d c a (childIn (starData d c) j.val _ (childrenFamily_other d c j) v) := by
  rintro ⟨u,he,_⟩
  have ht := congrArg (portTag (starData d c)) he
  change some j.val=some d.2.2.1 at ht
  exact j.property (Option.some.inj ht)

lemma childIn_of_cast (g : GraftedData) (j : BlackPort g.patch) (c : Code) (hc : g.children j=c)
    (v : RealChildVertex (g.children j)) :
    childIn g j c hc (hc ▸ v)=Sum.inr ⟨j,v⟩ := by cases hc;rfl

lemma embed_not_below (d : InfiniteStarSeed) (c : Code) (a : List Bool) (v : Carrier d c a) :
    ¬ActiveBelow d c a (embed d c a v) := by
  rcases v with i | ⟨j,v⟩ | v
  · rintro ⟨u,he,_⟩
    have ht := congrArg (portTag (starData d c)) he
    cases ht
  · rintro ⟨u,he,_⟩
    have ht := congrArg (portTag (starData d c)) he
    change some j.val=some d.2.2.1 at ht
    exact j.property (Option.some.inj ht)
  · rintro ⟨u,he,hu⟩
    have hv := childIn_injective (starData d c) d.2.2.1 c (childrenFamily_active d c) he
    exact v.property (hv.symm ▸ hu)

lemma actual_common_region_surjective (d : InfiniteStarSeed) (c : Code) (a : List Bool)
    (v : GraftVertex (starData d c)) (hv : ¬ActiveBelow d c a v) :
    ∃ x : Carrier d c a,embed d c a x=v := by
  classical
  cases v with
  | inl i => exact ⟨Sum.inl i,rfl⟩
  | inr q =>
    obtain ⟨j,v⟩ := q
    by_cases hj : j=d.2.2.1
    · subst j
      let q : RealChildVertex c := (childrenFamily_active d c) ▸ v
      have he : childIn (starData d c) d.2.2.1 c (childrenFamily_active d c) q=Sum.inr ⟨d.2.2.1,v⟩ :=
        childIn_of_cast (starData d c) d.2.2.1 c (childrenFamily_active d c) v
      have hq : ¬Below c a q.val := fun hb => hv ⟨q,he.symm,hb⟩
      exact ⟨Sum.inr (Sum.inr ⟨q,hq⟩),he⟩
    · let jo : OtherPort d.1 d.2.2.1 := ⟨j,hj⟩
      let q : RealChildVertex (finiteChildCode (d.2.2.2.1 jo)) := (childrenFamily_other d c jo) ▸ v
      refine ⟨Sum.inr (Sum.inl ⟨jo,q⟩),?_⟩
      exact childIn_of_cast (starData d c) j _ (childrenFamily_other d c jo) v

/-- WHOLE actual common-region identification for either child code,
including epsilon0/1, ALL other subtrees and all actual root vertices. -/
def actualCommonRegionEquiv (d : InfiniteStarSeed) (c : Code) (a : List Bool) :
    Carrier d c a ≃ {v : GraftVertex (starData d c) // ¬ActiveBelow d c a v} :=
  Equiv.ofBijective (fun v => ⟨embed d c a v,embed_not_below d c a v⟩)
    ⟨fun _ _ he => embed_injective d c a (congrArg Subtype.val he),by
      intro v
      obtain ⟨x,hx⟩ := actual_common_region_surjective d c a v.val v.property
      exact ⟨x,Subtype.ext hx⟩⟩

end WP.V5.Brownian.BC.StarPrefixCarrier
