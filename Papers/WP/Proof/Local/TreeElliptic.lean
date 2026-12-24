import Papers.WP.Proof.Local.TreePathHelly
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Fixed sets of literal simplicial tree automorphisms. An elliptic
automorphism fixes the midpoint of each of its displacement paths. -/

noncomputable section
set_option autoImplicit false
universe u

namespace WP.V5.Local.TreeActions
open Set SimpleGraph

variable {V : Type u} (G : SimpleGraph V) (hG : G.IsTree)
include hG

private theorem path_length_eq_dist {x y : V} (p : G.Walk x y) (hp : p.IsPath) :
    p.length = G.dist x y := by
  obtain ⟨q,hq⟩ := (hG.connected.preconnected x y).exists_walk_length_eq_dist
  have hQ : q.IsPath := q.isPath_of_length_eq_dist hq
  rw [(hG.existsUnique_path x y).unique hp hQ]
  exact hq

private theorem iso_dist_eq (e : G ≃g G) (x y : V) : G.dist (e x) (e y) = G.dist x y := by
  obtain ⟨p,hp,_⟩ := hG.existsUnique_path x y
  change G.dist (e.toHom x) (e.toHom y) = G.dist x y
  rw [← path_length_eq_dist G hG p hp,
    ← path_length_eq_dist G hG (p.map e.toHom) (hp.map e.injective),Walk.length_map]

theorem connected_fixed_vertices (e : G ≃g G) (hFix : ∃ v, e v = v) :
    (G.induce {v : V | e v = v}).Connected := by
  have : Nonempty {v : V | e v = v} := ⟨⟨hFix.choose,hFix.choose_spec⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p,hp,_⟩ := hG.existsUnique_path x.val y.val
  let q : G.Walk x.val y.val := (p.map e.toHom).copy x.property y.property
  have hq : q.IsPath := (Walk.isPath_copy _ _ _).mpr (hp.map e.injective)
  have he : q = p := (hG.existsUnique_path x.val y.val).unique hq hp
  have hmem : ∀ v ∈ p.support, v ∈ {v : V | e v = v} := by
    intro v hv
    obtain ⟨n,rfl,_⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have h := congrArg (fun w : G.Walk x.val y.val => w.getVert n) he
    change e.toHom (p.getVert n) = p.getVert n
    simpa only [q,Walk.getVert_copy,Walk.getVert_map] using h
  exact ⟨p.induce _ hmem⟩

private theorem fixed_balanced_vertex (e : G ≃g G)
    {z : V} (hz : e z = z) (x : V) (r : G.Walk x (e x)) (hr : r.IsPath) :
    ∃ w ∈ r.support, e w = w ∧ G.dist x w = G.dist (e x) w := by
  classical
  obtain ⟨p,hp,_⟩ := hG.existsUnique_path z x
  let q : G.Walk z (e x) := (p.map e.toHom).copy hz rfl
  have hq : q.IsPath := (Walk.isPath_copy _ _ _).mpr (hp.map e.injective)
  obtain ⟨w,hwp,hwq,hwr⟩ := tree_three_path_median G hG p q r hp hq hr
  have he : p.takeUntil w hwp = q.takeUntil w hwq :=
    (hG.existsUnique_path z w).unique (hp.takeUntil hwp) (hq.takeUntil hwq)
  let n := (p.takeUntil w hwp).length
  have hpw : p.getVert n = w := p.getVert_length_takeUntil hwp
  have hqw : q.getVert n = w := by
    have hn : n = (q.takeUntil w hwq).length := congrArg Walk.length he
    rw [hn]
    exact q.getVert_length_takeUntil hwq
  have hEq : q.getVert n = e (p.getVert n) := by
    simp only [q,Walk.getVert_copy,Walk.getVert_map]
    rfl
  have hw : e w = w := by rw [hpw,hqw] at hEq; exact hEq.symm
  refine ⟨w,hwr,hw,?_⟩
  simpa only [hw] using (iso_dist_eq G hG e x w).symm

private theorem balanced_vertex_eq {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    {u v : V} (hu : u ∈ p.support) (hv : v ∈ p.support)
    (huD : G.dist x u = G.dist y u) (hvD : G.dist x v = G.dist y v) : u = v := by
  classical
  have hSplit (w : V) (hw : w ∈ p.support) :
      G.dist x w + G.dist y w = p.length := by
    rw [SimpleGraph.dist_comm (u := y),← path_length_eq_dist G hG _ (hp.takeUntil hw),
      ← path_length_eq_dist G hG _ (hp.dropUntil hw),Walk.length_dropUntil,Walk.length_takeUntil]
    have hIdx : p.support.idxOf w ≤ p.length := by
      have h := p.length_takeUntil_le_length hw
      rwa [Walk.length_takeUntil] at h
    omega
  have hU := hSplit u hu
  have hV := hSplit v hv
  have hDist : G.dist x u = G.dist x v := by omega
  rw [← path_length_eq_dist G hG _ (hp.takeUntil hu),
    ← path_length_eq_dist G hG _ (hp.takeUntil hv)] at hDist
  have he := congrArg p.getVert hDist
  rwa [Walk.getVert_length_takeUntil,Walk.getVert_length_takeUntil] at he

/-- If two actual tree automorphisms and their product fix vertices, then
the two fixed sets have a common vertex. The common point is the unique
balanced vertex of the same displacement path in opposite directions. -/
theorem fixed_sets_meet_of_product_fixes (a b : G ≃g G)
    {p q x : V} (hp : a p = p) (hq : b q = q) (hx : a (b x) = x) :
    ∃ v, a v = v ∧ b v = v := by
  obtain ⟨r,hr,_⟩ := hG.existsUnique_path x (b x)
  obtain ⟨u,hu,huB,huD⟩ := fixed_balanced_vertex G hG b hq x r hr
  let s : G.Walk (b x) (a (b x)) := r.reverse.copy rfl hx.symm
  have hs : s.IsPath := (Walk.isPath_copy _ _ _).mpr hr.reverse
  obtain ⟨v,hv,hvA,hvD⟩ := fixed_balanced_vertex G hG a hp (b x) s hs
  have hv' : v ∈ r.support := by simpa only [s,Walk.support_copy,Walk.support_reverse,List.mem_reverse] using hv
  rw [hx] at hvD
  have he := balanced_vertex_eq G hG r hr hu hv' huD hvD.symm
  exact ⟨u,he.symm ▸ hvA,huB⟩


private theorem path_dist_split {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    {w : V} (hw : w ∈ p.support) : G.dist a w + G.dist w b = G.dist a b := by
  classical
  rw [←path_length_eq_dist G hG _ (hp.takeUntil hw),
      ←path_length_eq_dist G hG _ (hp.dropUntil hw),←path_length_eq_dist G hG p hp,
      Walk.length_takeUntil,Walk.length_dropUntil]
  have he : p.support.idxOf w ≤ p.length := by
    have h := p.length_takeUntil_le_length hw
    rwa [Walk.length_takeUntil] at h
  omega

private theorem path_getVert_dist {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    {w : V} (hw : w ∈ p.support) : p.getVert (G.dist a w) = w := by
  classical
  rw [←path_length_eq_dist G hG _ (hp.takeUntil hw),Walk.getVert_length_takeUntil]

omit hG in
private theorem path_dist_getVerts {a b : V} (p : G.Walk a b) {i j : ℕ}
    (hij : i ≤ j) : G.dist (p.getVert i) (p.getVert j) ≤ j-i := by
  have h := G.dist_le ((p.drop i).take (j-i))
  have hLength : ((p.drop i).take (j-i)).length ≤ j-i := by
    rw [Walk.take_length]
    exact min_le_left _ _
  simpa only [Walk.drop_getVert,Nat.add_sub_of_le hij] using h.trans hLength

/-- A genuine graph automorphism preserving a nonempty finite set of vertices
has a fixed vertex, provided it cannot invert an edge. The diameter midpoint
is a vertex or a single preserved edge. -/
theorem fixed_vertex_of_invariant_finite_set [DecidableEq V] (e : G ≃g G)
    (hinv : ∀ a b, G.Adj a b → ¬(e a = b ∧ e b = a))
    (S : Finset V) (hS : S.Nonempty) (hInv : S.image e = S) :
    ∃ x, e x = x := by
  classical
  obtain ⟨q0,hq0,hMax⟩ := (S ×ˢ S).exists_max_image (fun q : V×V => G.dist q.1 q.2)
    (by obtain ⟨x,hx⟩ := hS; exact ⟨(x,x),Finset.mem_product.mpr ⟨hx,hx⟩⟩)
  let a := q0.1
  let b := q0.2
  have ha : a ∈ S := (Finset.mem_product.mp hq0).1
  have hb : b ∈ S := (Finset.mem_product.mp hq0).2
  let n := G.dist a b
  let r := (n+1)/2
  let l := n/2
  have hD (x y : V) (hx : x ∈ S) (hy : y ∈ S) : G.dist x y ≤ n :=
    hMax (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
  obtain ⟨p,hp,_⟩ := hG.existsUnique_path a b
  have hpLen : p.length = n := path_length_eq_dist G hG p hp
  let u := p.getVert l
  let v := p.getVert r
  let Center (y : V) := ∀ z ∈ S, G.dist y z ≤ r
  have hMid (z : V) : ∃ w ∈ p.support,
      G.dist a w + G.dist w b = n ∧
      G.dist a w + G.dist w z = G.dist a z ∧
      G.dist b w + G.dist w z = G.dist b z := by
    obtain ⟨pA,hA,_⟩ := hG.existsUnique_path a z
    obtain ⟨pB,hB,_⟩ := hG.existsUnique_path b z
    obtain ⟨w,hwp,hwa,hwb⟩ := tree_three_path_median G hG p pA pB hp hA hB
    exact ⟨w,hwp,path_dist_split G hG p hp hwp,
      path_dist_split G hG pA hA hwa,path_dist_split G hG pB hB hwb⟩
  have hCenter (i : ℕ) (hil : l ≤ i) (hir : i ≤ r) : Center (p.getVert i) := by
    intro z hz
    obtain ⟨w,hwp,hpD,hAz,hBz⟩ := hMid z
    have hW := path_getVert_dist G hG p hp hwp
    have hTriangle := hG.connected.dist_triangle (u := p.getVert i) (v := w) (w := z)
    have hLeft := hD a z ha hz
    have hRight := hD b z hb hz
    rw [SimpleGraph.dist_comm (u := b) (v := w)] at hBz
    by_cases h : i ≤ G.dist a w
    · have hP := path_dist_getVerts G p h
      rw [hW] at hP
      dsimp only [l,r] at hil hir ⊢
      omega
    · have hP := path_dist_getVerts G p (le_of_not_ge h)
      rw [hW,SimpleGraph.dist_comm] at hP
      dsimp only [l,r] at hil hir ⊢
      omega
  have hlr : l ≤ r := by dsimp only [l,r]; omega
  have hu : Center u := hCenter l le_rfl hlr
  have hv : Center v := hCenter r hlr le_rfl
  have hOnly (z : V) (hz : Center z) : z = u ∨ z = v := by
    obtain ⟨w,hwp,hpD,hAz,hBz⟩ := hMid z
    have hza := hz a ha
    have hzb := hz b hb
    rw [SimpleGraph.dist_comm (u := z)] at hza hzb
    rw [SimpleGraph.dist_comm (u := b) (v := w)] at hBz
    have hd : G.dist w z=0 := by dsimp only [r] at hza hzb; omega
    have hwz : w=z := hG.connected.dist_eq_zero_iff.mp hd
    have he : G.dist a w = l ∨ G.dist a w = r := by
      dsimp only [l,r] at hza hzb ⊢
      omega
    have hW := path_getVert_dist G hG p hp hwp
    rcases he with hl | hr
    · exact Or.inl (by rw [hl,hwz] at hW; exact hW.symm)
    · exact Or.inr (by rw [hr,hwz] at hW; exact hW.symm)
  have hE (x : V) (hx : Center x) : Center (e x) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (hInv.symm ▸ hz)
    rw [iso_dist_eq G hG e]
    exact hx w hw
  rcases hOnly (e u) (hE u hu) with h | h
  · exact ⟨u,h⟩
  by_cases he : u = v
  · exact ⟨u,h.trans he.symm⟩
  have hvu : e v = u :=
    (hOnly (e v) (hE v hv)).resolve_right (fun hh => he (e.injective (h.trans hh.symm)))
  have hN : r=l+1 := by
    have hlne : l ≠ r := fun hh => he (congrArg p.getVert hh)
    dsimp only [l,r] at hlne ⊢
    omega
  have hlt : l < p.length := by
    rw [hpLen]
    dsimp only [l,r] at hN ⊢
    omega
  have hAdj : G.Adj u v := by
    change G.Adj (p.getVert l) (p.getVert r)
    rw [hN]
    exact p.adj_getVert_succ hlt
  exact (hinv u v hAdj ⟨h,hvu⟩).elim

end WP.V5.Local.TreeActions
