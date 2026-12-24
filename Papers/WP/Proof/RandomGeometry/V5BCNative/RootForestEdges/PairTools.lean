import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestEdges.Addresses

/-! The actual Paired relation depends exactly on its two stored addresses.
Complete real child cones preserve it in BOTH directions. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestEdges
open Common VertexRoot P0RootProposal RootForestAddresses
open WP.V5.Brownian.BC.Geometry

lemma paired_address_congr (c d : Code) (u v : Vertex c) (a b : Vertex d)
    (hu : u.val=a.val) (hv : v.val=b.val) (j k : Fin 3) :
    Paired c u j v k ↔ Paired d a j b k := by
  unfold Paired AdjacentSides
  rw [hu,hv]

lemma adjacent_real_iff (c : Code) (u v : Vertex c) (p q : List Bool)
    (hu : u.val=some p) (hv : v.val=some q) (j k : Fin 3) :
    AdjacentSides c u j v k ↔ k=0 ∧ ∃ b : Bool,q=p++[b] ∧ j=(if b then 2 else 1) := by
  constructor
  · rintro ⟨hk,a,hvA,hroot | hchild⟩
    · obtain ⟨_,hn,_⟩ := hroot
      rw [hu] at hn
      cases hn
    · obtain ⟨r,b,ha,hur,hj⟩ := hchild
      have hA : a=q := Option.some.inj (hvA.symm.trans hv)
      have hr : r=p := Option.some.inj (hur.symm.trans hu)
      exact ⟨hk,b,by simpa only [hA,hr] using ha,hj⟩
  · rintro ⟨hk,b,hq,hj⟩
    exact ⟨hk,q,hv,Or.inr ⟨p,b,hq,hu,hj⟩⟩

lemma adjacent_real_prepend (c d : Code) (u v : Vertex c) (a b : Vertex d)
    (A p q : List Bool) (hu : u.val=some (A++p)) (hv : v.val=some (A++q))
    (ha : a.val=some p) (hb : b.val=some q) (j k : Fin 3) :
    AdjacentSides c u j v k ↔ AdjacentSides d a j b k := by
  rw [adjacent_real_iff c u v (A++p) (A++q) hu hv,
    adjacent_real_iff d a b p q ha hb]
  constructor
  · rintro ⟨hk,t,ht,hj⟩
    refine ⟨hk,t,?_,hj⟩
    apply List.append_cancel_left (as := A)
    simpa only [List.append_assoc] using ht
  · rintro ⟨hk,t,ht,hj⟩
    exact ⟨hk,t,by simp only [ht,List.append_assoc],hj⟩

lemma paired_real_prepend (c d : Code) (u v : Vertex c) (a b : Vertex d)
    (A p q : List Bool) (hu : u.val=some (A++p)) (hv : v.val=some (A++q))
    (ha : a.val=some p) (hb : b.val=some q) (j k : Fin 3) :
    Paired c u j v k ↔ Paired d a j b k := by
  exact or_congr (adjacent_real_prepend c d u v a b A p q hu hv ha hb j k)
    (adjacent_real_prepend c d v u b a A q p hv hu hb ha k j)

end WP.V5.Brownian.BC.RootForestEdges
