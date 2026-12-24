import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.FiniteWindow

noncomputable section
namespace WP.V5.Brownian.BC.HeadBlob
open WP.V5.Brownian.BC.Geometry VertexRoot FirstCut Common

/-- The actual descendant side of the edge entering address `p`. -/
def Below (c : Code) (p : List Bool) (v : Vertex c) : Prop :=
  ∃ q : List Bool, v.val = some q ∧ p.IsPrefix q

theorem prefix_crossing {a p : List Bool} {b : Bool}
    (hy : a.IsPrefix (p ++ [b])) (hx : ¬ a.IsPrefix p) : a = p ++ [b] := by
  apply hy.eq_of_length_le
  have hlen : p.length < a.length := by
    by_contra hn
    exact hx (List.prefix_of_prefix_length_le hy (List.prefix_append p [b]) (by omega))
  simp only [List.length_append, List.length_singleton]
  omega

theorem adjacent_crossing (c : Code) (p : List Bool) (b : Bool)
    (u v : Vertex c) (hu : u.val = some p) (hv : v.val = some (p ++ [b]))
    (x y : Vertex c) (j k : Fin 3) (hxy : AdjacentSides c x j y k)
    (hnx : ¬ Below c (p ++ [b]) x) (hy : Below c (p ++ [b]) y) :
    x = u ∧ y = v ∧ j = (if b then 2 else 1) ∧ k = 0 := by
  rcases hxy with ⟨hk,q,hyq,hroot | hchild⟩
  · rcases hroot with ⟨rfl,_,_⟩
    rcases hy with ⟨r,hr,hpr⟩
    have : r = [] := Option.some.inj (hr.symm.trans hyq)
    subst r
    have := hpr.length_le
    simp at this
  · rcases hchild with ⟨s,d,hqd,hxs,hj⟩
    rcases hy with ⟨r,hr,hpr⟩
    have hrq : r = q := Option.some.inj (hr.symm.trans hyq)
    subst r
    have hns : ¬ (p ++ [b]).IsPrefix s := fun h => hnx ⟨s,hxs,h⟩
    have he : p ++ [b] = s ++ [d] := prefix_crossing (hqd ▸ hpr) hns
    have hp : p = s := List.append_inj_left' he (by simp)
    subst s
    have hb : b = d := by simpa using List.append_cancel_left he
    subst d
    refine ⟨Subtype.ext (hxs.trans hu.symm),Subtype.ext ?_,hj,hk⟩
    exact hyq.trans (congrArg some hqd) |>.trans hv.symm


theorem paired_crossing (c : Code) (p : List Bool) (b : Bool)
    (u v : Vertex c) (hu : u.val = some p) (hv : v.val = some (p ++ [b]))
    (x y : Vertex c) (j k : Fin 3) (hxy : Paired c x j y k)
    (hnx : ¬ Below c (p ++ [b]) x) (hy : Below c (p ++ [b]) y) :
    x = u ∧ y = v ∧ j = (if b then 2 else 1) ∧ k = 0 := by
  rcases hxy with ha | ha
  · exact adjacent_crossing c p b u v hu hv x y j k ha hnx hy
  · rcases ha with ⟨_,q,hxq,hroot | hchild⟩
    · rcases hroot with ⟨_,hyn,_⟩
      rcases hy with ⟨r,hyr,_⟩
      have he : some r = none := hyr.symm.trans hyn
      cases he
    · rcases hchild with ⟨r,d,hqr,hyr,_⟩
      rcases hy with ⟨s,hys,hps⟩
      have : s = r := Option.some.inj (hys.symm.trans hyr)
      subst s
      exact False.elim (hnx ⟨q,hxq,hqr ▸ hps.trans (List.prefix_append r [d])⟩)

theorem below_parent_of_below_child (c : Code) (a : List Bool)
    (x y : Vertex c) (j k : Fin 3) (hxy : AdjacentSides c x j y k)
    (hx : Below c a x) : Below c a y := by
  rcases hxy with ⟨_,p,hyp,hroot | hchild⟩
  · rcases hroot with ⟨_,hxn,_⟩
    rcases hx with ⟨q,hxq,_⟩
    have he : some q = none := hxq.symm.trans hxn
    cases he
  · rcases hchild with ⟨q,b,hpq,hxq,_⟩
    rcases hx with ⟨r,hxr,har⟩
    have : r = q := Option.some.inj (hxr.symm.trans hxq)
    subst r
    exact ⟨p,hyp,hpq ▸ har.trans (List.prefix_append q [b])⟩

theorem noncut_below_iff (c : Code) (p : List Bool) (b : Bool)
    (u v : Vertex c) (hu : u.val = some p) (hv : v.val = some (p ++ [b]))
    (hcut : CutPair c u (if b then 2 else 1) v 0)
    (x y : Vertex c) (hxy : NoncutNeighbours c x y) :
    Below c (p ++ [b]) x ↔ Below c (p ++ [b]) y := by
  rcases hxy with ⟨j,k,hpaired,hn⟩
  have forward : ∀ (x y : Vertex c) (j k : Fin 3),
      AdjacentSides c x j y k →
      ¬ (NonobtuseHalf c x j ∧ NonobtuseHalf c y k) →
      (Below c (p ++ [b]) x ↔ Below c (p ++ [b]) y) := by
    intro x y j k hadj hnon
    refine ⟨below_parent_of_below_child c _ x y j k hadj,?_⟩
    intro hy
    by_contra hx
    rcases adjacent_crossing c p b u v hu hv x y j k hadj hx hy with ⟨rfl,rfl,rfl,rfl⟩
    exact hnon ⟨hcut.2.1,hcut.2.2⟩
  rcases hpaired with ha | ha
  · exact forward x y j k ha hn
  · exact (forward y x k j ha (fun h => hn ⟨h.2,h.1⟩)).symm

theorem same_blob_below_iff (c : Code) (p : List Bool) (b : Bool)
    (u v : Vertex c) (hu : u.val = some p) (hv : v.val = some (p ++ [b]))
    (hcut : CutPair c u (if b then 2 else 1) v 0)
    (x y : Vertex c) (hxy : blobProjection c x = blobProjection c y) :
    Below c (p ++ [b]) x ↔ Below c (p ++ [b]) y := by
  have he := (blobProjection_eq_iff c x y).mp hxy
  clear hxy
  induction he with
  | rel x y h => exact noncut_below_iff c p b u v hu hv hcut x y h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end WP.V5.Brownian.BC.HeadBlob
