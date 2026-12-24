import Papers.WP.Proof.External.Classical.ActualSeamLocalTraceLifts

/-! A combinatorial adjacency and lifts at a single cusped metric
determine the indexing network for all lengths. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut
open FourCusp

variable {V : Type*} {N : V → V → Prop}

/-- Incidence of the unweighted simple-curve complex. -/
structure SeamIncidence (N : V → V → Prop) : Prop where
  symm : ∀ {a b}, N a b → N b a
  irrefl : ∀ a, ¬ N a a
  connected : ∀ a b, Relation.ReflTransGen N a b
  link : ∀ {a b c}, N a b → N a c → Relation.ReflTransGen (Triangle N a) b c
  exchange : ∀ {a b c}, Triangle N a b c →
    ∃ d, d ≠ a ∧ Triangle N d b c ∧
      ∀ e, e ≠ a → Triangle N e b c → e = d

theorem SeamIncidence.torus (I : SeamIncidence N) {l : V → ℝ} (pos : ∀ v, 0 < l v)
    (h : torusLocalLifts 0 (fun v => physicalCuspTrace (l v)) N) :
    TraceNetwork N (fun v => physicalCuspTrace (l v)) := by
  refine ⟨I.symm, I.irrefl, I.connected, I.link, I.exchange,
    fun v => two_lt_physicalCuspTrace (pos v), ?_, ?_⟩
  · intro a b c t
    obtain ⟨d, ne, u, _⟩ := I.exchange t
    obtain ⟨A, B, hx, hy, hz, _, he⟩ := h t u ne.symm
    have e := oneBoundary_matrix_fricke A B
    rw [hx, hy, hz, he, show physicalCuspTrace 0 = 2 by simp [physicalCuspTrace]] at e
    linear_combination e
  · intro a b c d t u ne
    exact h.flip t u ne

variable {j : V → Fin 3} {l : V → ℝ}

private theorem cuspRelation (I : SeamIncidence N) (pos : ∀ v, 0 < l v)
    (h : fourLocalLifts (fun _ => 0) j l N) {a b c} (t : Triangle N a b c) :
    halfTrace (l a) ^ 2 + halfTrace (l b) ^ 2 + halfTrace (l c) ^ 2 =
      halfTrace (l a) * halfTrace (l b) * halfTrace (l c) := by
  obtain ⟨d, ne, u, _⟩ := I.exchange t
  obtain ⟨_, A, B, C, ha, hb, hd, hc, hx, hy, hz, _⟩ := h t u ne.symm
  have two : physicalCuspTrace 0 = 2 := by simp [physicalCuspTrace]
  have e := four_parabolic_fricke A B C (ha.trans two) (hb.trans two) (hc.trans two) (hd.trans two)
  rw [hx, hy, hz] at e
  have hp (v : V) : 0 < halfTrace (l v) := lt_trans (by norm_num) (two_lt_halfTrace _ (pos v))
  apply fricke_halfTrace_eq _ _ _ (hp a) (hp b) (hp c)
  rw [halfTrace_sq, halfTrace_sq, halfTrace_sq, fricke]
  unfold fricke physicalCuspTrace at e
  linear_combination e

private theorem positiveFlip {x y z w : ℝ} (hx : 2 < x) (hy : 2 < y)
    (hw : 2 < w) (h : x ^ 2 + y ^ 2 + z ^ 2 = x * y * z)
    (e : w ^ 2 - 2 = (y ^ 2 - 2) * (z ^ 2 - 2) - 8 - (x ^ 2 - 2)) :
    x + w = y * z := by
  rw [fricke_exchange x y z h] at e
  have hpos : 0 < y * z - x := by
    apply pos_of_mul_pos_right _ (show 0 ≤ x by linarith)
    nlinarith [sq_pos_of_pos (show 0 < y by linarith only [hy])]
  nlinarith

theorem SeamIncidence.four (I : SeamIncidence N) (pos : ∀ v, 0 < l v)
    (h : fourLocalLifts (fun _ => 0) j l N) :
    TraceNetwork N (fun v => halfTrace (l v)) := by
  refine ⟨I.symm, I.irrefl, I.connected, I.link, I.exchange,
    fun v => two_lt_halfTrace _ (pos v), fun t => cuspRelation I pos h t, ?_⟩
  intro a b c d t u ne
  obtain ⟨_, A, B, C, ha, hb, hd, hc, hx, hy, hz, hw⟩ := h t u ne
  have two : physicalCuspTrace 0 = 2 := by simp [physicalCuspTrace]
  have e := four_parabolic_exchange A B C (ha.trans two) (hb.trans two) (hc.trans two)
    (hd.trans two)
  rw [hx, hy, hz, hw] at e
  refine positiveFlip (two_lt_halfTrace _ (pos a)) (two_lt_halfTrace _ (pos b))
    (two_lt_halfTrace _ (pos d)) (cuspRelation I pos h t) ?_
  rw [halfTrace_sq, halfTrace_sq, halfTrace_sq, halfTrace_sq]
  rw [eq_sub_iff_add_eq, add_comm]
  exact e

end WP.V5.GenuineChildCut
