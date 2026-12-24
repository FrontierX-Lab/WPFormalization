import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixGluing.PairTools

/-! BOTH directions of all original graftPaired cases on full-q epsilon0/1
common regions, including the first-real-vertex/port0 attachments. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace WP.V5.Brownian.BC.StarPrefixGluing
open Common VertexRoot FirstCut HeadBlob RootForestEdges RootForestGeometry StarPrefixCarrier
open WP.V5.Brownian.BC.Geometry

section Prefix
variable (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
  (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)

lemma actual_common_paired
    (v u : Carrier d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (j k : Fin 3) :
    graftPaired (starData d (finiteChildCode t)) (embed _ _ _ v) j (embed _ _ _ u) k ↔
      graftPaired (infiniteGraftedData d)
        (embed _ _ _ (carrierEquiv d t h T ht v)) j
        (embed _ _ _ (carrierEquiv d t h T ht u)) k := by
  rcases v with i | ⟨p,a⟩ | a
  · rcases u with l | ⟨q,b⟩ | b
    · change graftPaired (starData d (finiteChildCode t)) (.inl i) j (.inl l) k ↔
        graftPaired (starData d (infiniteChildCode d.2.2.2.2)) (.inl i) j (.inl l) k
      rw [paired_root_root,paired_root_root]
      rfl
    · change graftPaired (starData d (finiteChildCode t)) (.inl i) j
        (childIn _ q.val _ (childrenFamily_other d (finiteChildCode t) q) b) k ↔
        graftPaired (starData d (infiniteChildCode d.2.2.2.2)) (.inl i) j
        (childIn _ q.val _ (childrenFamily_other d (infiniteChildCode d.2.2.2.2) q) b) k
      erw [paired_root_child,paired_root_child]
      rfl
    · change graftPaired (starData d (finiteChildCode t)) (.inl i) j
        (childIn _ d.2.2.1 _ (childrenFamily_active d (finiteChildCode t)) b.val) k ↔
        graftPaired (starData d (infiniteChildCode d.2.2.2.2)) (.inl i) j
        (childIn _ d.2.2.1 _ (childrenFamily_active d (infiniteChildCode d.2.2.2.2))
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht b).val) k
      erw [paired_root_child,paired_root_child]
      rfl
  · rcases u with l | ⟨q,b⟩ | b
    · erw [paired_symm_iff,paired_symm_iff (infiniteGraftedData d)]
      change graftPaired (starData d (finiteChildCode t)) (.inl l) k
        (childIn _ p.val _ (childrenFamily_other d (finiteChildCode t) p) a) j ↔
        graftPaired (starData d (infiniteChildCode d.2.2.2.2)) (.inl l) k
        (childIn _ p.val _ (childrenFamily_other d (infiniteChildCode d.2.2.2.2) p) a) j
      erw [paired_root_child,paired_root_child]
      rfl
    · change graftPaired (starData d (finiteChildCode t))
        (childIn _ p.val _ (childrenFamily_other d (finiteChildCode t) p) a) j
        (childIn _ q.val _ (childrenFamily_other d (finiteChildCode t) q) b) k ↔
        graftPaired (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ p.val _ (childrenFamily_other d (infiniteChildCode d.2.2.2.2) p) a) j
        (childIn _ q.val _ (childrenFamily_other d (infiniteChildCode d.2.2.2.2) q) b) k
      by_cases hpq : p=q
      · subst q
        erw [paired_same_child,paired_same_child]
      · have hn : p.val≠q.val := fun he => hpq (Subtype.ext he)
        exact iff_of_false
          (paired_other_child_false (starData d (finiteChildCode t)) p.val q.val hn
            _ _ (childrenFamily_other d _ p) (childrenFamily_other d _ q) a b j k)
          (paired_other_child_false (starData d (infiniteChildCode d.2.2.2.2)) p.val q.val hn
            _ _ (childrenFamily_other d _ p) (childrenFamily_other d _ q) a b j k)
    · change graftPaired (starData d (finiteChildCode t))
        (childIn _ p.val _ (childrenFamily_other d (finiteChildCode t) p) a) j
        (childIn _ d.2.2.1 _ (childrenFamily_active d (finiteChildCode t)) b.val) k ↔
        graftPaired (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ p.val _ (childrenFamily_other d (infiniteChildCode d.2.2.2.2) p) a) j
        (childIn _ d.2.2.1 _ (childrenFamily_active d (infiniteChildCode d.2.2.2.2))
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht b).val) k
      exact iff_of_false
        (paired_other_child_false (starData d (finiteChildCode t)) p.val d.2.2.1 p.property
          _ _ (childrenFamily_other d _ p) (childrenFamily_active d _) a b.val j k)
        (paired_other_child_false (starData d (infiniteChildCode d.2.2.2.2)) p.val d.2.2.1 p.property
          _ _ (childrenFamily_other d _ p) (childrenFamily_active d _) a
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht b).val j k)
  · rcases u with l | ⟨q,b⟩ | b
    · erw [paired_symm_iff,paired_symm_iff (infiniteGraftedData d)]
      change graftPaired (starData d (finiteChildCode t)) (.inl l) k
        (childIn _ d.2.2.1 _ (childrenFamily_active d (finiteChildCode t)) a.val) j ↔
        graftPaired (starData d (infiniteChildCode d.2.2.2.2)) (.inl l) k
        (childIn _ d.2.2.1 _ (childrenFamily_active d (infiniteChildCode d.2.2.2.2))
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht a).val) j
      erw [paired_root_child,paired_root_child]
      rfl
    · change graftPaired (starData d (finiteChildCode t))
        (childIn _ d.2.2.1 _ (childrenFamily_active d (finiteChildCode t)) a.val) j
        (childIn _ q.val _ (childrenFamily_other d (finiteChildCode t) q) b) k ↔
        graftPaired (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ d.2.2.1 _ (childrenFamily_active d (infiniteChildCode d.2.2.2.2))
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht a).val) j
        (childIn _ q.val _ (childrenFamily_other d (infiniteChildCode d.2.2.2.2) q) b) k
      exact iff_of_false
        (paired_other_child_false (starData d (finiteChildCode t)) d.2.2.1 q.val (Ne.symm q.property)
          _ _ (childrenFamily_active d _) (childrenFamily_other d _ q) a.val b j k)
        (paired_other_child_false (starData d (infiniteChildCode d.2.2.2.2)) d.2.2.1 q.val (Ne.symm q.property)
          _ _ (childrenFamily_active d _) (childrenFamily_other d _ q)
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht a).val b j k)
    · change graftPaired (starData d (finiteChildCode t))
        (childIn _ d.2.2.1 _ (childrenFamily_active d (finiteChildCode t)) a.val) j
        (childIn _ d.2.2.1 _ (childrenFamily_active d (finiteChildCode t)) b.val) k ↔
        graftPaired (starData d (infiniteChildCode d.2.2.2.2))
        (childIn _ d.2.2.1 _ (childrenFamily_active d (infiniteChildCode d.2.2.2.2))
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht a).val) j
        (childIn _ d.2.2.1 _ (childrenFamily_active d (infiniteChildCode d.2.2.2.2))
          (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht b).val) k
      erw [paired_same_child,paired_same_child]
      exact paired_address_congr _ _ _ _ _ _ rfl rfl j k

end Prefix
end WP.V5.Brownian.BC.StarPrefixGluing
