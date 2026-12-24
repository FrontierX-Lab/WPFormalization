import Papers.WP.Proof.Local.GenuineCutModuli.ActualFourCuspFrickeTreeSum
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FinCases

/-! A geometric trace network with the local four-cusp edge and triangle
relations carries the full positive trace recursion, with each label counted once. -/

noncomputable section
set_option autoImplicit false

/-! Local uniqueness in a parabolic trace graph. Once two neighbors
of a curve are both shorter and consecutive in its link, every other
neighbor is strictly longer. The proof uses connectivity of the link
and the elementary exchange relation. -/


namespace WP.V5.GenuineChildCut.FourCusp

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ}

/-- A face with a distinguished first vertex and ordered opposite side. -/
def Triangle (N : V → V → Prop) (x y z : V) : Prop := N x y ∧ N y z ∧ N z x

/-- Local incidence and numerical hypotheses of the four-cusp trace
graph. The only topological hypotheses are connectivity of the graph
and connectivity of each individual link. -/
structure TraceNetwork (N : V → V → Prop) (f : V → ℝ) : Prop where
  symm : ∀ {a b}, N a b → N b a
  irrefl : ∀ a, ¬ N a a
  connected : ∀ a b, Relation.ReflTransGen N a b
  link : ∀ {a b c}, N a b → N a c → Relation.ReflTransGen (Triangle N a) b c
  exchange : ∀ {a b c}, Triangle N a b c →
    ∃ d, d ≠ a ∧ Triangle N d b c ∧
      ∀ e, e ≠ a → Triangle N e b c → e = d
  large : ∀ a, 2 < f a
  relation : ∀ {a b c}, Triangle N a b c →
    f a ^ 2 + f b ^ 2 + f c ^ 2 = f a * f b * f c
  vieta : ∀ {a b c d}, Triangle N a b c → Triangle N d b c → a ≠ d →
    f a + f d = f b * f c

namespace TraceNetwork

variable (G : TraceNetwork N f) {x a b c d : V}

theorem rotate (h : Triangle N a b c) : Triangle N b c a :=
  ⟨h.2.1, h.2.2, h.1⟩

include G in
theorem reflect (h : Triangle N a b c) : Triangle N a c b :=
  ⟨G.symm h.2.2, G.symm h.2.1, G.symm h.1⟩

/-- A fixed center and a starting consecutive pair in its link. -/
private inductive Fan (N : V → V → Prop) (f : V → ℝ) (x a b : V) : V → Prop
  | first : Fan N f x a b a
  | second : Fan N f x a b b
  | climb {u v} : Fan N f x a b u → Triangle N x u v →
      f x < f v → f u < f v → Fan N f x a b v

include G in
private theorem grow (h₁ : Triangle N x a b) (h₂ : Triangle N x b c)
    (hne : c ≠ a) (hle : f a ≤ max (f x) (f b)) :
    f x < f c ∧ f b < f c := by
  have hv := G.vieta (rotate h₁) (rotate (G.reflect h₂)) hne.symm
  have hx := G.large x
  have hb := G.large b
  have hp : 2 * max (f x) (f b) < f b * f x := by
    rcases le_total (f x) (f b) with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  have hh : max (f x) (f b) < f c := by linarith
  exact ⟨(le_max_left _ _).trans_lt hh, (le_max_right _ _).trans_lt hh⟩

include G in
private theorem fan_step (h : Triangle N x a b) (ha : f a < f x) (hb : f b < f x)
    (hc : Fan N f x a b c) (ht : Triangle N x c d) : Fan N f x a b d := by
  cases hc with
  | first =>
    by_cases he : d = b
    · exact he.symm ▸ Fan.second
    have hg := G.grow (G.reflect h) ht he (hb.le.trans (le_max_left _ _))
    exact .climb .first ht hg.1 hg.2
  | second =>
    by_cases he : d = a
    · exact he.symm ▸ Fan.first
    have hg := G.grow h ht he (ha.le.trans (le_max_left _ _))
    exact .climb .second ht hg.1 hg.2
  | @climb u v hu huv h₁ h₂ =>
    by_cases he : d = u
    · exact he.symm ▸ hu
    have hg := G.grow huv ht he (h₂.le.trans (le_max_right _ _))
    exact .climb (.climb hu huv h₁ h₂) ht hg.1 hg.2

include G in
/-- A shorter neighboring face determines both shorter neighbors
uniquely, even at a surface with equal lengths elsewhere. -/
theorem short_neighbors (h : Triangle N x a b) (ha : f a < f x) (hb : f b < f x)
    (hc : N x c) : c = a ∨ c = b ∨ f x < f c := by
  have hrs : Fan N f x a b c := by
    have hp := G.link h.1 hc
    clear hc
    induction hp with
    | refl => exact .first
    | tail _ hstep ih => exact G.fan_step h ha hb ih hstep
  cases hrs with
  | first => exact Or.inl rfl
  | second => exact Or.inr (Or.inl rfl)
  | climb _ _ hgt _ => exact Or.inr (Or.inr hgt)

include G in
/-- The next smaller vertex in the oriented tree can be recognized
from the introduced curve alone. -/
theorem ordered_short_pair_unique (h : Triangle N x a b) (h' : Triangle N x c d)
    (hab : f a < f b) (hbx : f b < f x) (hcd : f c < f d) (hdx : f d < f x) :
    a = c ∧ b = d := by
  have hc := G.short_neighbors h (hab.trans hbx) hbx h'.1
  have hd := G.short_neighbors h (hab.trans hbx) hbx (G.symm h'.2.2)
  rcases hc with hc | hc | hc
  · subst c
    rcases hd with hd | hd | hd
    · exact (lt_irrefl _ (hd ▸ hcd)).elim
    · exact ⟨rfl, hd.symm⟩
    · exact (not_lt_of_ge hdx.le hd).elim
  · subst c
    rcases hd with hd | hd | hd
    · subst d
      exact (not_lt_of_ge hab.le hcd).elim
    · exact (lt_irrefl _ (hd ▸ hcd)).elim
    · exact (not_lt_of_ge hdx.le hd).elim
  · exact (not_lt_of_ge (hcd.trans hdx).le hc).elim

end TraceNetwork
end WP.V5.GenuineChildCut.FourCusp

/-! Identify the binary half-trace recursion with the exact labels on a
connected two-completion graph. The graph labels are retained even when
the numerical traces coincide. -/


namespace WP.V5.GenuineChildCut.FourCusp

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ} {m : ℝ}

namespace TraceNetwork

variable (G : TraceNetwork N f) {a b c : V}

/-- The unique vertex across an oriented edge. -/
def flip (h : Triangle N a b c) : V := (G.exchange h).choose

theorem flip_ne (h : Triangle N a b c) : G.flip h ≠ a :=
  (G.exchange h).choose_spec.1

theorem flip_face (h : Triangle N a b c) : Triangle N (G.flip h) b c :=
  (G.exchange h).choose_spec.2.1

theorem flip_eq (h : Triangle N a b c) {d : V} (h' : Triangle N d b c) :
    d = a ∨ d = G.flip h := by
  by_cases hd : d = a
  · exact Or.inl hd
  · exact Or.inr ((G.exchange h).choose_spec.2.2 d hd h')

theorem flip_value (h : Triangle N a b c) : f (G.flip h) = f b * f c - f a := by
  linarith [G.vieta h (G.flip_face h) (G.flip_ne h).symm]

include G in
theorem ne_of_edge (h : N a b) : a ≠ b := by
  rintro rfl
  exact G.irrefl _ h

include G in
theorem triangle_reduction (h : Triangle N a b c) :
    ∃ (x y z : V) (t : ReducedTriple), Triangle N x y z ∧
      f x = t.x ∧ f y = t.y ∧ f z = t.z := by
  let t : TraceTriple := ⟨f a, f b, f c, G.large a, G.large b, G.large c, G.relation h⟩
  obtain ⟨u, hu, hr⟩ := t.exists_reduced
  have hex : ∃ x y z, Triangle N x y z ∧ f x = u.x ∧ f y = u.y ∧ f z = u.z := by
    clear hr
    induction hu with
    | refl => exact ⟨a, b, c, h, rfl, rfl, rfl⟩
    | tail _ step ih =>
      obtain ⟨x, y, z, hxyz, hx, hy, hz⟩ := ih
      rcases step with rfl | rfl
      · exact ⟨y, z, x, rotate hxyz, hy, hz, hx⟩
      · refine ⟨G.flip hxyz, y, z, G.flip_face hxyz, ?_, hy, hz⟩
        rw [G.flip_value, hx, hy, hz]
        rfl
  obtain ⟨x, y, z, hxyz, hx, hy, hz⟩ := hex
  exact ⟨x, y, z, u.toReduced hr, hxyz, hx, hy, hz⟩

end TraceNetwork

/-- A geometric lift of the initial numerical triangle. -/
structure CentralFace (N : V → V → Prop) (f : V → ℝ) where
  a : V
  b : V
  c : V
  t : ReducedTriple
  face : Triangle N a b c
  ha : f a = t.x
  hb : f b = t.y
  hc : f c = t.z

/-- Geometric labels for a directed numerical trace edge. -/
structure LabeledEdge (N : V → V → Prop) (f : V → ℝ) (m : ℝ) where
  x : V
  y : V
  z : V
  edge : TraceEdge m
  face : Triangle N x y z
  hx : f x = edge.x
  hy : f y = edge.y
  hz : f z = edge.z

namespace LabeledEdge

variable (e : LabeledEdge N f m) (G : TraceNetwork N f)

/-- The newly introduced label on this edge. -/
def introduced : V := G.flip e.face

theorem introduced_face : Triangle N (e.introduced G) e.y e.z := G.flip_face e.face

theorem introduced_value : f (e.introduced G) = e.edge.across := by
  rw [introduced, G.flip_value, e.hx, e.hy, e.hz]
  rfl

theorem old_le : f e.x ≤ f (e.introduced G) := by
  rw [e.hx, e.introduced_value, TraceEdge.across]
  linarith [e.edge.outgoing]

theorem left_lt : f e.y < f (e.introduced G) :=
  e.hy.trans_lt (e.edge.y_lt_across.trans_eq (e.introduced_value G).symm)

theorem right_lt : f e.z < f (e.introduced G) :=
  e.hz.trans_lt (e.edge.z_lt_across.trans_eq (e.introduced_value G).symm)

theorem old_not_neighbor : ¬ N (e.introduced G) e.x := by
  intro h
  rcases G.short_neighbors (e.introduced_face G) (e.left_lt G) (e.right_lt G) h with
    hxy | hxz | hgt
  · exact G.ne_of_edge e.face.1 hxy
  · exact G.ne_of_edge e.face.2.2 hxz.symm
  · exact (not_lt_of_ge (e.old_le G)) hgt

/-- The two permitted forward moves successively drop each retained vertex. -/
def next (side : Bool) : LabeledEdge N f m :=
  match side with
  | false => ⟨e.y, e.z, e.introduced G, e.edge.left,
      TraceNetwork.rotate (e.introduced_face G), e.hy, e.hz, e.introduced_value G⟩
  | true => ⟨e.z, e.y, e.introduced G, e.edge.right,
      TraceNetwork.rotate (G.reflect (e.introduced_face G)), e.hz, e.hy,
      e.introduced_value G⟩

theorem next_z (s : Bool) : (e.next G s).z = e.introduced G := by cases s <;> rfl

theorem next_lt (s : Bool) : f (e.next G s).y < f (e.next G s).z := by
  cases s
  · exact e.right_lt G
  · exact e.left_lt G

theorem next_injective : Function.Injective (fun s => (e.next G s).y) := by
  intro s t h
  cases s <;> cases t
  · rfl
  · exact (G.ne_of_edge e.face.2.1 h.symm).elim
  · exact (G.ne_of_edge e.face.2.1 h).elim
  · rfl

/-- A finite word in the two forward moves. -/
def walk : List Bool → LabeledEdge N f m → LabeledEdge N f m
  | [], t => t
  | s :: w, t => walk w (t.next G s)

theorem walk_snoc (w : List Bool) (s : Bool) :
    walk G (w ++ [s]) e = (walk G w e).next G s := by
  induction w generalizing e with
  | nil => rfl
  | cons a w ih => exact ih (e.next G a)

theorem walk_edge (w : List Bool) :
    (walk G w e).edge = TraceEdge.follow w e.edge := by
  induction w generalizing e with
  | nil => rfl
  | cons a w ih =>
    cases a
    · exact ih (e.next G false)
    · exact ih (e.next G true)

end LabeledEdge
end WP.V5.GenuineChildCut.FourCusp

/-! Each introduced curve in the rooted trace recursion occurs only
once. The proof recognizes the parent by its larger retained neighbor. -/


namespace WP.V5.GenuineChildCut.FourCusp.CentralFace

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ}
variable (F : CentralFace N f) (G : TraceNetwork N f)

/-- Start the three sectors at the three opposite sides. -/
def start (i : Fin 3) : LabeledEdge N f F.t.lower :=
  if i = 0 then ⟨F.a, F.b, F.c, F.t.first, F.face, F.ha, F.hb, F.hc⟩
  else if i = 1 then
    ⟨F.b, F.c, F.a, F.t.second, TraceNetwork.rotate F.face, F.hb, F.hc, F.ha⟩
  else
    ⟨F.c, F.a, F.b, F.t.third, TraceNetwork.rotate (TraceNetwork.rotate F.face),
      F.hc, F.ha, F.hb⟩

def center (i : Fin 3) : V := (F.start i).x

private theorem center_cases (i j : Fin 3) :
    j = i ∨ F.center j = (F.start i).y ∨ F.center j = (F.start i).z := by
  fin_cases i <;> fin_cases j <;> simp [center, start]

theorem side_centers (i : Fin 3) :
    (∃ j, F.center j = (F.start i).y) ∧ (∃ j, F.center j = (F.start i).z) := by
  fin_cases i
  · exact ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩
  · exact ⟨⟨2, rfl⟩, ⟨0, rfl⟩⟩
  · exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩

include G in
theorem center_neighbors {i j : Fin 3} (hne : i ≠ j) : N (F.center i) (F.center j) := by
  rcases F.center_cases i j with he | he | he
  · exact (hne he.symm).elim
  · rw [he]
    exact (F.start i).face.1
  · rw [he]
    exact G.symm (F.start i).face.2.2

include G in
theorem center_injective : Function.Injective F.center := by
  intro i j h
  by_contra hne
  exact G.ne_of_edge (F.center_neighbors G hne) h

/-- Directed step at the end of an actual finite word. -/
def atWord (i : Fin 3) (w : List Bool) : LabeledEdge N f F.t.lower :=
  LabeledEdge.walk G w (F.start i)

/-- The new geometric vertex, with the full labels retained. -/
def newAt (i : Fin 3) (w : List Bool) : V := (F.atWord G i w).introduced G

theorem atWord_snoc (i : Fin 3) (w : List Bool) (s : Bool) :
    F.atWord G i (w ++ [s]) = (F.atWord G i w).next G s :=
  (F.start i).walk_snoc G w s

theorem newAt_increases (i : Fin 3) (w : List Bool) (s : Bool) :
    f (F.newAt G i w) < f (F.newAt G i (w ++ [s])) := by
  have h := (F.atWord G i (w ++ [s])).right_lt G
  rw [F.atWord_snoc, LabeledEdge.next_z] at h
  unfold newAt
  rw [F.atWord_snoc]
  exact h

theorem center_le_new (i j : Fin 3) (w : List Bool) :
    f (F.center j) ≤ f (F.newAt G i w) := by
  induction w using List.reverseRecOn with
  | nil =>
    rcases F.center_cases i j with he | he | he
    · subst j
      exact (F.start i).old_le G
    · rw [he]
      exact ((F.start i).left_lt G).le
    · rw [he]
      exact ((F.start i).right_lt G).le
  | append_singleton w s ih => exact ih.trans (F.newAt_increases G i w s).le

theorem new_ne_center (i j : Fin 3) (w : List Bool) :
    F.newAt G i w ≠ F.center j := by
  induction w using List.reverseRecOn with
  | nil =>
    rcases F.center_cases i j with he | he | he
    · subst j
      exact G.flip_ne (F.start i).face
    · rw [he]
      exact G.ne_of_edge ((F.start i).introduced_face G).1
    · rw [he]
      exact (G.ne_of_edge ((F.start i).introduced_face G).2.2).symm
  | append_singleton w s _ =>
    have h := (F.center_le_new G i j w).trans_lt (F.newAt_increases G i w s)
    exact fun he => h.ne (congrArg f he.symm)

private theorem first_injective {i j : Fin 3} (h : F.newAt G i [] = F.newAt G j []) :
    i = j := by
  by_contra hne
  have hn : ¬ N (F.newAt G i []) (F.center i) := (F.start i).old_not_neighbor G
  rw [h] at hn
  rcases F.center_cases j i with he | he | he
  · exact hne he
  · rw [he] at hn
    exact hn ((F.start j).introduced_face G).1
  · rw [he] at hn
    exact hn (G.symm ((F.start j).introduced_face G).2.2)

private theorem first_ne_child (i j : Fin 3) (w : List Bool) (s : Bool) :
    F.newAt G i [] ≠ F.newAt G j (w ++ [s]) := by
  intro he
  have hn : N (F.newAt G i []) (F.newAt G j w) := by
    rw [he]
    have h := G.symm ((F.atWord G j (w ++ [s])).introduced_face G).2.2
    rw [F.atWord_snoc, LabeledEdge.next_z] at h
    unfold newAt
    rw [F.atWord_snoc]
    exact h
  have hlt := F.newAt_increases G j w s
  rw [← he] at hlt
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := F.side_centers i
  rcases G.short_neighbors ((F.start i).introduced_face G) ((F.start i).left_lt G)
      ((F.start i).right_lt G) hn with h | h | h
  · exact F.new_ne_center G j p w (h.trans hp.symm)
  · exact F.new_ne_center G j q w (h.trans hq.symm)
  · exact (not_lt_of_ge hlt.le) h

private theorem children_equal {i j : Fin 3} {w v : List Bool} {s t : Bool}
    (he : F.newAt G i (w ++ [s]) = F.newAt G j (v ++ [t])) :
    ((F.atWord G i w).next G s).y = ((F.atWord G j v).next G t).y ∧
      F.newAt G i w = F.newAt G j v := by
  let p := F.atWord G i w
  let q := F.atWord G j v
  unfold newAt at he
  rw [F.atWord_snoc, F.atWord_snoc] at he
  have hface := (q.next G t).introduced_face G
  change (p.next G s).introduced G = (q.next G t).introduced G at he
  have hlt := (q.next G t).right_lt G
  rw [← he] at hface hlt
  obtain ⟨h₁, h₂⟩ := G.ordered_short_pair_unique ((p.next G s).introduced_face G)
    hface (p.next_lt G s) ((p.next G s).right_lt G) (q.next_lt G t) hlt
  rw [LabeledEdge.next_z, LabeledEdge.next_z] at h₂
  exact ⟨h₁, h₂⟩

theorem newAt_injective (i j : Fin 3) (w v : List Bool)
    (he : F.newAt G i w = F.newAt G j v) : i = j ∧ w = v := by
  induction w using List.reverseRecOn generalizing v with
  | nil =>
    induction v using List.reverseRecOn with
    | nil => exact ⟨F.first_injective G he, rfl⟩
    | append_singleton v t _ => exact (F.first_ne_child G i j v t he).elim
  | append_singleton w s ih =>
    induction v using List.reverseRecOn with
    | nil => exact (F.first_ne_child G j i w s he.symm).elim
    | append_singleton v t _ =>
      obtain ⟨hside, hparent⟩ := F.children_equal G he
      obtain ⟨rfl, rfl⟩ := ih v hparent
      have hst := (F.atWord G i w).next_injective G hside
      exact ⟨rfl, by rw [hst]⟩

end WP.V5.GenuineChildCut.FourCusp.CentralFace

/-! Every physical label in a connected trace graph is reached. One
directed step exposes both of its child edges and either the two other
root edges or its sibling and its parent. Link connectivity then gives
the entire star of every reached vertex. -/


namespace WP.V5.GenuineChildCut.FourCusp.CentralFace

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ}
variable (F : CentralFace N f) (G : TraceNetwork N f)
variable {x y z : V}

/-- A pair of labels is witnessed when it forms the retained side
of a directed edge, in either order. -/
def Witnessed (x y : V) : Prop :=
  ∃ i w, (x = (F.atWord G i w).y ∧ y = (F.atWord G i w).z) ∨
    (y = (F.atWord G i w).y ∧ x = (F.atWord G i w).z)

theorem Witnessed.symm (h : F.Witnessed G x y) : F.Witnessed G y x := by
  obtain ⟨i, w, h⟩ := h
  exact ⟨i, w, h.symm⟩

theorem side_witnessed (i : Fin 3) (w : List Bool) :
    F.Witnessed G (F.atWord G i w).y (F.atWord G i w).z :=
  ⟨i, w, Or.inl ⟨rfl, rfl⟩⟩

theorem forward_witnessed (i : Fin 3) (w : List Bool) :
    F.Witnessed G (F.atWord G i w).y (F.newAt G i w) ∧
      F.Witnessed G (F.atWord G i w).z (F.newAt G i w) := by
  have h₁ := F.side_witnessed G i (w ++ [true])
  have h₂ := F.side_witnessed G i (w ++ [false])
  rw [F.atWord_snoc] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem backward_witnessed (i : Fin 3) (w : List Bool) :
    F.Witnessed G (F.atWord G i w).y (F.atWord G i w).x ∧
      F.Witnessed G (F.atWord G i w).z (F.atWord G i w).x := by
  induction w using List.reverseRecOn with
  | nil =>
    have ha := F.side_witnessed G 0 []
    have hb := F.side_witnessed G 1 []
    have hc := F.side_witnessed G 2 []
    fin_cases i
    · exact ⟨Witnessed.symm F G hc, hb⟩
    · exact ⟨Witnessed.symm F G ha, hc⟩
    · exact ⟨Witnessed.symm F G hb, ha⟩
  | append_singleton w s _ =>
    rw [F.atWord_snoc]
    obtain ⟨hl, hr⟩ := F.forward_witnessed G i w
    have h := F.side_witnessed G i w
    cases s
    · exact ⟨Witnessed.symm F G h, Witnessed.symm F G hl⟩
    · exact ⟨h, Witnessed.symm F G hr⟩

theorem witnessed_third (h : F.Witnessed G x y) (ht : Triangle N z x y) :
    F.Witnessed G x z ∧ F.Witnessed G y z := by
  obtain ⟨i, w, he⟩ := h
  have hh (h' : Triangle N z (F.atWord G i w).y (F.atWord G i w).z) :
      F.Witnessed G (F.atWord G i w).y z ∧ F.Witnessed G (F.atWord G i w).z z := by
    rcases G.flip_eq (F.atWord G i w).face h' with rfl | rfl
    · exact F.backward_witnessed G i w
    · exact F.forward_witnessed G i w
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hh ht
  · exact (hh (G.reflect ht)).symm

theorem witnessed_star (h : F.Witnessed G x y) (hy : N x y) (hz : N x z) :
    F.Witnessed G x z := by
  have hp := G.link hy hz
  clear hz
  induction hp with
  | refl => exact h
  | tail _ hface ih =>
      exact (F.witnessed_third G ih (TraceNetwork.rotate (TraceNetwork.rotate hface))).1

theorem all_witnessed (x : V) : ∃ y, F.Witnessed G x y ∧ N x y := by
  have hp := G.connected F.b x
  induction hp with
  | refl => exact ⟨F.c, F.side_witnessed G 0 [], F.face.2.1⟩
  | @tail u v _ hstep ih =>
    obtain ⟨y, hy, hny⟩ := ih
    exact ⟨u, Witnessed.symm F G (F.witnessed_star G hy hny hstep), G.symm hstep⟩

def Seen (x : V) : Prop := (∃ i, x = F.center i) ∨ ∃ i w, x = F.newAt G i w

theorem seen_side (i : Fin 3) (w : List Bool) :
    F.Seen G (F.atWord G i w).y ∧ F.Seen G (F.atWord G i w).z := by
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := F.side_centers i
    exact ⟨Or.inl ⟨p, hp.symm⟩, Or.inl ⟨q, hq.symm⟩⟩
  | append_singleton w s ih =>
    rw [F.atWord_snoc, LabeledEdge.next_z]
    refine ⟨?_, Or.inr ⟨i, w, rfl⟩⟩
    cases s
    · exact ih.2
    · exact ih.1

theorem seen_all (x : V) : F.Seen G x := by
  obtain ⟨y, ⟨i, w, he⟩, _⟩ := F.all_witnessed G x
  rcases he with ⟨hx, _⟩ | ⟨_, hx⟩
  · rw [hx]
    exact (F.seen_side G i w).1
  · rw [hx]
    exact (F.seen_side G i w).2

end WP.V5.GenuineChildCut.FourCusp.CentralFace

/-! A geometric enumeration of the positive trace tree obtained from
the local exchange laws and connectivity. Numerical coincidences do not
identify different geometric labels. -/


namespace WP.V5.GenuineChildCut.FourCusp

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ}

private abbrev SectorCode := Fin 3 ⊕ Fin 3 × List Bool

private def addressCode : Address ≃ SectorCode where
  toFun := Sum.elim Sum.inl
    (Sum.elim (fun w => Sum.inr (0, w))
      (Sum.elim (fun w => Sum.inr (1, w)) (fun w => Sum.inr (2, w))))
  invFun := Sum.elim Sum.inl fun p =>
    if p.1 = 0 then Sum.inr (.inl p.2)
    else if p.1 = 1 then Sum.inr (.inr (.inl p.2)) else Sum.inr (.inr (.inr p.2))
  left_inv a := by rcases a with i | w | w | w <;> rfl
  right_inv c := by
    rcases c with i | ⟨i, w⟩
    · rfl
    · fin_cases i <;> rfl

namespace CentralFace

variable (F : CentralFace N f) (G : TraceNetwork N f)

private def vertex : SectorCode → V :=
  Sum.elim F.center fun p => F.newAt G p.1 p.2

private theorem vertex_bijective : Function.Bijective (F.vertex G) := by
  constructor
  · rintro (i | ⟨i, w⟩) (j | ⟨j, v⟩) h
    · exact congrArg Sum.inl (F.center_injective G h)
    · exact (F.new_ne_center G j i v h.symm).elim
    · exact (F.new_ne_center G i j w h).elim
    · obtain ⟨rfl, rfl⟩ := F.newAt_injective G i j w v h
      rfl
  · intro x
    rcases F.seen_all G x with ⟨i, rfl⟩ | ⟨i, w, rfl⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (i, w), rfl⟩

/-- The actual recursive enumeration of every vertex, once. -/
def enumeration : Address ≃ V := addressCode.trans (Equiv.ofBijective _ (F.vertex_bijective G))

theorem enumeration_value (a : Address) : f (F.enumeration G a) = F.t.traceAt a := by
  rcases a with i | w | w | w
  · fin_cases i
    · exact F.ha
    · exact F.hb
    · exact F.hc
  · change f (F.newAt G 0 w) = (TraceEdge.follow w F.t.first).across
    exact ((F.atWord G 0 w).introduced_value G).trans
      (congrArg TraceEdge.across ((F.start 0).walk_edge G w))
  · change f (F.newAt G 1 w) = (TraceEdge.follow w F.t.second).across
    exact ((F.atWord G 1 w).introduced_value G).trans
      (congrArg TraceEdge.across ((F.start 1).walk_edge G w))
  · change f (F.newAt G 2 w) = (TraceEdge.follow w F.t.third).across
    exact ((F.atWord G 2 w).introduced_value G).trans
      (congrArg TraceEdge.across ((F.start 2).walk_edge G w))

end CentralFace

/-- No global arithmetic parametrization or independently assumed tree
enumeration is required. -/
theorem TraceNetwork.exists_enumeration (G : TraceNetwork N f) {a b c : V}
    (h : Triangle N a b c) :
    ∃ (t : ReducedTriple) (e : Address ≃ V), ∀ i, f (e i) = t.traceAt i := by
  obtain ⟨x, y, z, t, hxyz, hx, hy, hz⟩ := G.triangle_reduction h
  let F : CentralFace N f := ⟨x, y, z, t, hxyz, hx, hy, hz⟩
  exact ⟨t, F.enumeration G, F.enumeration_value G⟩

end WP.V5.GenuineChildCut.FourCusp

namespace WP.V5.GenuineChildCut.FourCusp

/-- The normalized gap sum is over the geometric labels themselves,
including all the labels that happen to have equal numerical traces. -/
theorem TraceNetwork.gap_tsum_ennreal {V : Type*} {N : V → V → Prop} {f : V → ℝ}
    (G : TraceNetwork N f) {a b c : V} (h : Triangle N a b c) :
    (∑' v, ENNReal.ofReal (2 * halfGap (f v))) = 1 := by
  obtain ⟨t, e, he⟩ := G.exists_enumeration h
  rw [← e.tsum_eq]
  simp_rw [he]
  exact t.gap_tsum_ennreal

end WP.V5.GenuineChildCut.FourCusp
