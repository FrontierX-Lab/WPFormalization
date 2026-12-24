import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourFaceBoundary
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! The finite successor graph has one edge for each original contour
corner. Darts retain the corner index, so distinct edges with the same
endpoints remain distinct. Their fibers identify the actual incident
darts at every vertex, including the added distinguished vertex. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot

universe u

namespace CyclicLabelledContour

variable {V : Type u} (c : CyclicLabelledContour V)

theorem successorTarget_unique {i : ℕ} {p q : Option ℕ}
    (hp : c.IsSuccessorTarget i p) (hq : c.IsSuccessorTarget i q) : p = q := by
  cases p with
  | none =>
      cases q with
      | none => rfl
      | some j =>
          change c.label (c.corner i) = c.minimum at hp
          obtain ⟨_, hj, _⟩ := hq
          have hlo := c.minimum_le (c.corner j)
          omega
  | some j =>
      cases q with
      | none =>
          change c.label (c.corner i) = c.minimum at hq
          obtain ⟨_, hj, _⟩ := hp
          have hlo := c.minimum_le (c.corner j)
          omega
      | some k => exact congrArg some (c.successorCorner_unique hp hq)

private theorem corner_period_mul (i k : ℕ) : c.corner (i + c.size * k) = c.corner i := by
  simpa only [Nat.cast_id, Nat.mul_comm c.size k] using (c.periodic.nat_mul k) i

/-- A shift by a whole number of turns translates the first successor
by the same amount, including its position before reducing modulo the period. -/
theorem successorTarget_iff_period_shift (i k : ℕ) (p : Option ℕ) :
    c.IsSuccessorTarget (i + c.size * k) (p.map (fun j => j + c.size * k)) ↔
      c.IsSuccessorTarget i p := by
  cases p with
  | none =>
      simp only [Option.map_none, IsSuccessorTarget, c.corner_period_mul]
  | some j =>
      change c.IsSuccessorCorner (i + c.size * k) (j + c.size * k) ↔
        c.IsSuccessorCorner i j
      unfold IsSuccessorCorner
      rw [c.corner_period_mul j k, c.corner_period_mul i k]
      constructor
      · rintro ⟨hij, hlabel, hfirst⟩
        refine ⟨by omega, hlabel, ?_⟩
        intro a hia haj
        have h := hfirst (a + c.size * k) (by omega) (by omega)
        simpa only [c.corner_period_mul] using h
      · rintro ⟨hij, hlabel, hfirst⟩
        refine ⟨by omega, hlabel, ?_⟩
        intro a hia haj
        have h := hfirst (a - c.size * k) (by omega) (by omega)
        have he := c.corner_period_mul (a - c.size * k) k
        rw [show a - c.size * k + c.size * k = a by omega] at he
        rwa [he]

end CyclicLabelledContour

/-- The actual finite list of corners, with the bound on the downward
label change applying also at the final corner. -/
structure FiniteLabelledContour (V : Type u) (n : ℕ) where
  size_pos : 0 < n
  vertex : Fin n → V
  visits : Function.Surjective vertex
  label : V → ℤ
  label_step : ∀ i : Fin n,
    label (vertex i) ≤ label (vertex ⟨(i.val + 1) % n, Nat.mod_lt _ size_pos⟩) + 1

namespace FiniteLabelledContour

variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)

noncomputable def contour : CyclicLabelledContour V :=
  CyclicLabelledContour.ofFiniteCorners n c.size_pos c.vertex c.visits c.label c.label_step

def wrap (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ c.size_pos⟩

@[simp] theorem contour_corner (i : ℕ) : c.contour.corner i = c.vertex (c.wrap i) := rfl

@[simp] theorem contour_corner_fin (i : Fin n) : c.contour.corner i.val = c.vertex i := by
  rw [c.contour_corner]
  exact congrArg c.vertex (Fin.ext (Nat.mod_eq_of_lt i.isLt))

@[simp] theorem contour_label (v : V) : c.contour.label v = c.label v := rfl

private theorem wrap_add_period (i k : ℕ) :
    c.wrap (i + n * k) = c.wrap i := by
  apply Fin.ext
  change (i + n * k) % n = i % n
  simp [Nat.add_mod]

/-- The unrolled target of an actual finite corner, when it is a corner.
The distinguished point is represented by `none`. -/
noncomputable def targetRank (i : Fin n) : Option ℕ :=
  (c.contour.exists_successorTarget i.val).choose

theorem targetRank_spec (i : Fin n) : c.contour.IsSuccessorTarget i.val (c.targetRank i) :=
  (c.contour.exists_successorTarget i.val).choose_spec

/-- The unrolled successor rank lies in the next single turn of the contour.
It occurs no later than any minimum corner in that turn. -/
theorem targetRank_in_next_turn (i : Fin n) {j : ℕ} (hj : c.targetRank i = some j) :
    i.val < j ∧ j < i.val + n := by
  have hs : c.contour.IsSuccessorCorner i.val j := by
    have h := c.targetRank_spec i
    rwa [hj] at h
  obtain ⟨v, hv⟩ := c.contour.minimum_attained
  obtain ⟨k, rfl⟩ := c.visits v
  have hkmin : c.contour.label (c.contour.corner k.val) = c.contour.minimum := by
    rwa [c.contour_corner_fin]
  have hik_ne : i.val ≠ k.val := by
    intro he
    have hjlabel := hs.2.1
    have hlo := c.contour.minimum_le (c.contour.corner j)
    rw [he, hkmin] at hjlabel
    omega
  refine ⟨hs.1, ?_⟩
  rcases lt_or_gt_of_ne hik_ne with hik | hki
  · have h := c.contour.successorCorner_le_later_minimum hs hik hkmin
    have hkn := k.isLt
    omega
  · have hk_next : c.contour.label (c.contour.corner (k.val + n)) = c.contour.minimum := by
      rw [show c.contour.corner (k.val + n) = c.contour.corner k.val from c.contour.periodic k.val]
      exact hkmin
    have h := c.contour.successorCorner_le_later_minimum hs
      (show i.val < k.val + n from lt_of_lt_of_le i.isLt (by omega)) hk_next
    omega

/-- Successor as a corner of the original cycle, or the added point. -/
noncomputable def target (i : Fin n) : Option (Fin n) := (c.targetRank i).map c.wrap

theorem target_eq_of_unrolled (i : ℕ) (p : Option ℕ) (hp : c.contour.IsSuccessorTarget i p) :
    c.target (c.wrap i) = p.map c.wrap := by
  let k := i / n
  let q := c.targetRank (c.wrap i)
  have hsplit : (c.wrap i).val + c.contour.size * k = i := Nat.mod_add_div i n
  have hq : c.contour.IsSuccessorTarget i (q.map (fun j => j + n * k)) := by
    rw [← hsplit]
    exact (c.contour.successorTarget_iff_period_shift (c.wrap i).val k q).mpr
      (c.targetRank_spec (c.wrap i))
  have he := c.contour.successorTarget_unique hq hp
  change q.map c.wrap = _
  rw [← he]
  cases q <;> simp only [Option.map_none, Option.map_some, c.wrap_add_period]

theorem target_eq_none_iff (i : Fin n) : c.target i = none ↔ c.label (c.vertex i) = c.contour.minimum := by
  have hspec := c.targetRank_spec i
  constructor
  · intro h
    cases hq : c.targetRank i with
    | none =>
        rw [hq] at hspec
        change c.contour.label (c.contour.corner i.val) = c.contour.minimum at hspec
        simpa only [c.contour_corner_fin, c.contour_label] using hspec
    | some j => simp [target, hq] at h
  · intro h
    have hn : c.contour.IsSuccessorTarget i.val none := by
      change c.contour.label (c.contour.corner i.val) = c.contour.minimum
      simpa only [c.contour_corner_fin, c.contour_label] using h
    have he := c.contour.successorTarget_unique hspec hn
    simp [target, he]

/-- Each original corner determines one undirected successor edge,
with two oriented darts. -/
abbrev Dart (n : ℕ) := Fin n × Bool

/-- The endpoint of the successor edge opposite its starting corner. -/
noncomputable def edgeTarget (i : Fin n) : Option V := (c.target i).map c.vertex

/-- Initial vertex of a dart. The reversal exchanges the starts and
ends of the same edge indexed by the exact original corner. -/
noncomputable def dartVertex (d : Dart n) : Option V :=
  if d.2 then c.edgeTarget d.1 else some (c.vertex d.1)

def dartFlip : Equiv.Perm (Dart n) where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv := by rintro ⟨i, b⟩; cases b <;> rfl
  right_inv := by rintro ⟨i, b⟩; cases b <;> rfl

theorem dartFlip_ne_self (d : Dart n) : dartFlip d ≠ d := by
  rintro h
  have he := congrArg Prod.snd h
  rcases d with ⟨i, b⟩
  cases b <;> contradiction

private theorem edgeTarget_eq_of_unrolled (i : ℕ) (p : Option ℕ)
    (hp : c.contour.IsSuccessorTarget i p) :
    c.edgeTarget (c.wrap i) = p.map c.contour.corner := by
  unfold edgeTarget
  rw [c.target_eq_of_unrolled i p hp]
  cases p <;> rfl

theorem down_edgeTarget (i : Fin n) : c.contour.Down (some (c.vertex i)) (c.edgeTarget i) := by
  have h := c.contour.successorTarget_down (c.targetRank_spec i)
  have hd : c.edgeTarget i = (c.targetRank i).map c.contour.corner := by
    unfold edgeTarget target
    cases c.targetRank i <;> rfl
  rwa [← hd, c.contour_corner_fin] at h

private theorem exists_edge_of_down {x y : Option V} (h : c.contour.Down x y) :
    ∃ i : Fin n, x = some (c.vertex i) ∧ y = c.edgeTarget i := by
  cases x with
  | none => exact False.elim h
  | some x =>
      cases y with
      | none =>
          change c.contour.label x = c.contour.minimum at h
          obtain ⟨i, rfl⟩ := c.visits x
          have ht := (c.target_eq_none_iff i).mpr h
          exact ⟨i, rfl, by simp [edgeTarget, ht]⟩
      | some y =>
          obtain ⟨i, j, hi, hj, hij, hlabel, hfirst⟩ := h
          have hp : c.contour.IsSuccessorTarget i (some j) := by
            change c.contour.IsSuccessorCorner i j
            exact ⟨hij, by rwa [hi, hj], by simpa only [hi] using hfirst⟩
          have ht := c.edgeTarget_eq_of_unrolled i (some j) hp
          exact ⟨c.wrap i, congrArg some hi.symm,
            by simpa only [Option.map_some, hj] using ht.symm⟩

/-- Forgetting the dart orientation and index gives exactly the undirected
successor graph, including when several corner edges have the same endpoints. -/
theorem adjacent_iff_exists_dart (x y : Option V) :
    c.contour.successorGraph.Adj x y ↔
      ∃ d : Dart n, c.dartVertex d = x ∧ c.dartVertex (dartFlip d) = y := by
  constructor
  · intro h
    change c.contour.Down x y ∨ c.contour.Down y x at h
    rcases h with h | h
    · obtain ⟨i, rfl, rfl⟩ := c.exists_edge_of_down h
      exact ⟨(i, false), rfl, rfl⟩
    · obtain ⟨i, rfl, rfl⟩ := c.exists_edge_of_down h
      exact ⟨(i, true), rfl, rfl⟩
  · rintro ⟨⟨i, b⟩, rfl, rfl⟩
    cases b
    · exact Or.inl (c.down_edgeTarget i)
    · exact Or.inr (c.down_edgeTarget i)

abbrev IncidentDart (v : Option V) := {d : Dart n // c.dartVertex d = v}

/-- Fibers hold the dart identities, including parallel edges. -/
noncomputable def dartFiberPartition : (Σ v : Option V, c.IncidentDart v) ≃ Dart n :=
  Equiv.sigmaFiberEquiv c.dartVertex

/-- A genuine contour corner has its own outgoing dart and the incoming
reverse darts whose exact corner target is that corner. -/
abbrev CornerDartBlock (i : Fin n) := Unit ⊕ {j : Fin n // c.target j = some i}

private def dartOfCornerBlock (v : V)
    (block : Σ i : {i : Fin n // c.vertex i = v}, c.CornerDartBlock i.val) :
    c.IncidentDart (some v) :=
  match block with
  | ⟨i, .inl _⟩ => ⟨(i.val, false), congrArg some i.property⟩
  | ⟨i, .inr j⟩ => ⟨(j.val, true), by
      change (c.target j.val).map c.vertex = some v
      rw [j.property, Option.map_some, i.property]⟩

/-- Darts at a real vertex are partitioned by its actual corners.
Fibers distinguish the target corner even when the same tree vertex
appears repeatedly in the contour. -/
noncomputable def incidentDartCornerBlockEquiv (v : V) :
    (Σ i : {i : Fin n // c.vertex i = v}, c.CornerDartBlock i.val) ≃
      c.IncidentDart (some v) := by
  refine Equiv.ofBijective (c.dartOfCornerBlock v) ⟨?_, ?_⟩
  · rintro ⟨i, a | a⟩ ⟨j, b | b⟩ he
    · cases a
      cases b
      have hij : i.val = j.val := congrArg (fun d => d.val.1) he
      cases Subtype.ext hij
      rfl
    · have hb : false = true := congrArg (fun d => d.val.2) he
      contradiction
    · have hb : true = false := congrArg (fun d => d.val.2) he
      contradiction
    · have hab : a.val = b.val := congrArg (fun d => d.val.1) he
      have hij : i.val = j.val := Option.some.inj (a.property.symm.trans (hab ▸ b.property))
      cases Subtype.ext hij
      cases Subtype.ext hab
      rfl
  · rintro ⟨⟨j, b⟩, he⟩
    cases b
    · have hv : c.vertex j = v := Option.some.inj he
      exact ⟨⟨⟨j, hv⟩, .inl ()⟩, rfl⟩
    · change (c.target j).map c.vertex = some v at he
      cases hj : c.target j with
      | none => simp [hj] at he
      | some i =>
          have hv : c.vertex i = v := by simpa only [hj, Option.map_some, Option.some.injEq] using he
          exact ⟨⟨⟨i, hv⟩, .inr ⟨j, hj⟩⟩, rfl⟩

noncomputable def degree (v : Option V) : ℕ := by
  classical
  exact Fintype.card (c.IncidentDart v)

private theorem dartVertex_true_eq_none_iff (i : Fin n) :
    c.dartVertex (i, true) = none ↔ c.label (c.vertex i) = c.contour.minimum := by
  have hmap : (c.target i).map c.vertex = none ↔ c.target i = none := by
    cases c.target i <;> simp
  exact hmap.trans (c.target_eq_none_iff i)

/-- Minimum-label corners and darts at the added point correspond
one-to-one, with the orientation pointing out of the added point. -/
def distinguishedDartEquiv :
    {i : Fin n // c.label (c.vertex i) = c.contour.minimum} ≃ c.IncidentDart none where
  toFun i := ⟨(i.val, true), (c.dartVertex_true_eq_none_iff i.val).mpr i.property⟩
  invFun d := ⟨d.val.1, by
    rcases d with ⟨⟨i, b⟩, he⟩
    cases b
    · change some (c.vertex i) = none at he
      contradiction
    · exact (c.dartVertex_true_eq_none_iff i).mp he⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨⟨i, b⟩, he⟩
    cases b
    · change some (c.vertex i) = none at he
      contradiction
    · rfl

/-- The degree at the added point counts exactly the minimum-label
corners of the original contour. -/
theorem distinguished_degree_eq_minimum_card :
    c.degree none = (Finset.univ.filter (fun i : Fin n =>
      c.label (c.vertex i) = c.contour.minimum)).card := by
  classical
  unfold degree
  rw [← Fintype.card_congr c.distinguishedDartEquiv]
  exact Fintype.card_subtype _

theorem distinguished_degree_pos : 0 < c.degree none := by
  classical
  obtain ⟨v, hv⟩ := c.contour.minimum_attained
  obtain ⟨i, rfl⟩ := c.visits v
  let _ : Nonempty (c.IncidentDart none) := ⟨c.distinguishedDartEquiv ⟨i, hv⟩⟩
  exact Fintype.card_pos

/-- Vertex fibers partition the actual darts, so the sum of degrees is
twice the number of corners, counting repeated endpoints with multiplicity. -/
theorem sum_degree [Fintype V] : ∑ v : Option V, c.degree v = 2 * n := by
  classical
  unfold degree
  rw [← Fintype.card_sigma, Fintype.card_congr c.dartFiberPartition]
  simp [Dart, Nat.mul_comm]

end FiniteLabelledContour

end WP.V5.Brownian.MeasuredReroot
