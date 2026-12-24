import Papers.WP.Proof.Topology.CanonicalOrientableBoundaryCircles
import Papers.WP.Proof.Topology.FiniteNativeGraphQuotient

/-! The full actual circle-image graph in the original standard orientable representative. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.CanonicalOrientableEuler

open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex NormalForm
open WP.Topology.PartialMatchingClassification
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.CanonicalOrientableBoundary.UniformMatching
open Set _root_.Topology

abbrev handleCorner := WP.Topology.CanonicalOrientableBoundary.H

abbrev Model (p b : ℕ) := Quot (OrientableRel p b)
abbrev Vertex (b : ℕ) := Option (Fin b)
abbrev Edge (p b : ℕ) := OrientableEdge p b

/-- Every edge is parameterized in its positive occurrence in the original word. -/
def position {p b : ℕ} : Edge p b → Corner p b
  | .a i => handleCorner p b i 0
  | .b i => handleCorner p b i 1
  | .c j => B p b j 0
  | .h j => B p b j 1

theorem get_position {p b : ℕ} (e : Edge p b) :
    (orientableBoundaryWord p b).get (position e) = SignedDart.pos e := by
  cases e with
  | a i => exact orientableBoundaryWord_get_handle_a_pos p b i
  | b i => exact orientableBoundaryWord_get_handle_b_pos p b i
  | c j => exact orientableBoundaryWord_get_boundary_c_pos p b j
  | h j => exact orientableBoundaryWord_get_boundary_h_pos p b j

theorem position_injective (p b : ℕ) : Function.Injective (@position p b) := by
  intro e f he
  have hh := congrArg (fun v => (orientableBoundaryWord p b).get v) he
  rw [get_position, get_position] at hh
  exact SignedDart.pos.inj hh

private theorem matching_mate (p b : ℕ) (v : Corner p b) :
    (matching p b).mate v = mate p b v := rfl

theorem mate_position_dart {p b : ℕ} (e : Edge p b)
    (hne : (matching p b).mate (position e) ≠ position e) :
    (orientableBoundaryWord p b).get ((matching p b).mate (position e)) = .neg e := by
  cases e with
  | a i =>
      rw [matching_mate]
      change (orientableBoundaryWord p b).get (mate p b (handleCorner p b i 0)) = _
      rw [mate_H]
      exact orientableBoundaryWord_get_handle_a_neg p b i
  | b i =>
      rw [matching_mate]
      change (orientableBoundaryWord p b).get (mate p b (handleCorner p b i 1)) = _
      rw [mate_H]
      exact orientableBoundaryWord_get_handle_b_neg p b i
  | c j =>
      rw [matching_mate]
      change (orientableBoundaryWord p b).get (mate p b (B p b j 0)) = _
      rw [mate_B]
      exact orientableBoundaryWord_get_boundary_c_neg p b j
  | h j =>
      exact False.elim (hne (by change mate p b (B p b j 1) = B p b j 1; rw [mate_B]; rfl))

theorem positive_pair_impossible {p b : ℕ} (e f : Edge p b)
    (hne : (matching p b).mate (position e) ≠ position e) :
    (matching p b).mate (position e) ≠ position f := by
  intro he
  have hh := congrArg (fun v => (orientableBoundaryWord p b).get v) he
  rw [mate_position_dart e hne, get_position] at hh
  cases hh

/-- One central vertex, plus the true endpoint of each free h_j loop. -/
def vertex (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (v : Vertex b) : Model p b :=
  cornerPoint p b (representative p b hvalid v)

def arc (p b : ℕ) (e : Edge p b) (t : unitInterval) : Model p b :=
  Quot.mk _ ((matching p b).arc (position e) t)

def start {p b : ℕ} : Edge p b → Vertex b
  | .a _ | .b _ | .c _ => none
  | .h j => some j

def finish {p b : ℕ} : Edge p b → Vertex b
  | .a _ | .b _ => none
  | .c j | .h j => some j

/-- The entire original circle image, including paired a/b/c arcs and the free h arcs. -/
def skeleton (p b : ℕ) : Set (Model p b) :=
  Quot.mk (OrientableRel p b) '' {z : Complex.ClosedUnitDisc | ‖z.val‖ = 1}

theorem representative_label (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (v : Vertex b) :
    label p b (representative p b hvalid v) = v := by
  cases v with
  | none => exact label_base p b hvalid
  | some j => rw [representative, label_B]; rfl

theorem vertex_injective (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Function.Injective (vertex p b hvalid) := by
  intro v w he
  have hh := (cornerPoint_eq_iff p b hvalid _ _).mp he
  simpa only [representative_label] using hh

theorem corner_eq_vertex (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (v : Corner p b) :
    cornerPoint p b v = vertex p b hvalid (label p b v) :=
  (cornerPoint_eq_iff p b hvalid _ _).mpr (representative_label p b hvalid _).symm

theorem label_position {p b : ℕ} (e : Edge p b) : label p b (position e) = start e := by
  cases e <;> simp only [position, start, label_H, label_B] <;> rfl

theorem label_next_position {p b : ℕ} (e : Edge p b) :
    label p b (WP.Topology.CanonicalOrientableBoundary.next (position e)) = finish e := by
  cases e with
  | a i =>
      change label p b (WP.Topology.CanonicalOrientableBoundary.next (handleCorner p b i 0)) = none
      rw [show WP.Topology.CanonicalOrientableBoundary.next (handleCorner p b i 0) =
        handleCorner p b i 1 from
        next_H_inner p b i (0 : Fin 3), label_H]
  | b i =>
      change label p b (WP.Topology.CanonicalOrientableBoundary.next (handleCorner p b i 1)) = none
      rw [show WP.Topology.CanonicalOrientableBoundary.next (handleCorner p b i 1) =
        handleCorner p b i 2 from
        next_H_inner p b i (1 : Fin 3), label_H]
  | c j =>
      change label p b (WP.Topology.CanonicalOrientableBoundary.next (B p b j 0)) = some j
      rw [show WP.Topology.CanonicalOrientableBoundary.next (B p b j 0) = B p b j 1 from
        next_B_inner p b j (0 : Fin 2), label_B]
      rfl
  | h j =>
      change label p b (WP.Topology.CanonicalOrientableBoundary.next (B p b j 1)) = some j
      rw [show WP.Topology.CanonicalOrientableBoundary.next (B p b j 1) = B p b j 2 from
        next_B_inner p b j (1 : Fin 2), label_B]
      rfl

theorem arc_start (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (e : Edge p b) :
    arc p b e 0 = vertex p b hvalid (start e) := by
  exact (corner_eq_vertex p b hvalid (position e)).trans
    (congrArg (vertex p b hvalid) (label_position e))

theorem arc_finish (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (e : Edge p b) :
    arc p b e 1 = vertex p b hvalid (finish e) := by
  unfold arc
  rw [arc_join, ← next_eq_finRotate]
  exact (corner_eq_vertex p b hvalid _).trans
    (congrArg (vertex p b hvalid) (label_next_position e))

theorem arc_continuous (p b : ℕ) (e : Edge p b) : Continuous (arc p b e) :=
  continuous_quot_mk.comp (continuous_arc (matching p b) (position e))

private theorem arc_eq_interior {n : ℕ} (M : FiniteSideMatching n) (hn : 0 < n)
    (i j : Fin n) (s t : unitInterval) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (he : M.arc i s = M.arc j t) : i = j ∧ s = t := by
  rcases (arc_eq_iff M hn i j s t).mp he with h | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
  · exact h
  · subst t
    norm_num at ht0
  · subst t
    norm_num at ht1

private theorem arc_not_vertex {n : ℕ} (M : FiniteSideMatching n) (hn : 0 < n)
    (i : Fin n) (t : unitInterval) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    ¬IsVertex M (M.arc i t) := by
  rintro ⟨v, he⟩
  rcases (vertex_arc_iff M hn v i t).mp he.symm with ⟨ht, _⟩ | ⟨ht, _⟩
  · subst t
    norm_num at ht0
  · subst t
    norm_num at ht1

private theorem eqvGen_vertex {n : ℕ} (M : FiniteSideMatching n) (hn : 0 < n)
    {x y : Complex.ClosedUnitDisc} (he : Relation.EqvGen M.relation x y)
    (hx : IsVertex M x) : IsVertex M y := by
  rcases (eqvGen_iff_normal M hn x y).mp he with rfl | hr | hc
  · exact hx
  · obtain ⟨_, j, _, _, hy⟩ := relation_at_vertex M hn hr hx
    exact ⟨j, hy⟩
  · obtain ⟨_, j, _, _, hy⟩ := hc
    exact ⟨j, hy⟩

theorem arc_avoids_vertex (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (t : unitInterval) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    arc p b e t ∉ Set.range (vertex p b hvalid) := by
  rintro ⟨v, he⟩
  have hq : Quot.mk (matching p b).relation
      ((matching p b).arc (representative p b hvalid v) 0) =
      Quot.mk _ ((matching p b).arc (position e) t) := by
    apply (matchingBenchmarkHomeomorph p b).injective
    exact he
  exact arc_not_vertex _ (word_pos p b hvalid) _ t ht0 ht1
    (eqvGen_vertex _ (word_pos p b hvalid) (Quot.eqvGen_exact hq) ⟨_, rfl⟩)

theorem arc_fibers (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (e f : Edge p b) (s t : unitInterval) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (he : arc p b e s = arc p b f t) : e = f ∧ s = t := by
  let M := matching p b
  have hn := word_pos p b hvalid
  have hq : Quot.mk M.relation (M.arc (position e) s) = Quot.mk _ (M.arc (position f) t) := by
    apply (matchingBenchmarkHomeomorph p b).injective
    exact he
  rcases (eqvGen_iff_normal M hn _ _).mp (Quot.eqvGen_exact hq) with heq | hr | hc
  · have hh := arc_eq_interior M hn _ _ s t ht0 ht1 heq
    exact ⟨position_injective p b hh.1, hh.2⟩
  · obtain ⟨i, hi, u, hx, hy⟩ := hr
    have hh := arc_eq_interior M hn (M.mate i) (position f) (unitInterval.symm u) t
      ht0 ht1 hy.symm
    have hu0 : 0 < (u : ℝ) := by
      have he' := congrArg Subtype.val hh.2
      simp only [unitInterval.coe_symm_eq] at he'
      linarith
    have hu1 : (u : ℝ) < 1 := by
      have he' := congrArg Subtype.val hh.2
      simp only [unitInterval.coe_symm_eq] at he'
      linarith
    have hi' := arc_eq_interior M hn (position e) i s u hu0 hu1 hx
    have hne : M.mate (position e) ≠ position e := by simpa only [hi'.1] using hi
    exact False.elim (positive_pair_impossible e f hne (by rw [hi'.1]; exact hh.1))
  · obtain ⟨_, j, _, _, hy⟩ := hc
    exact False.elim (arc_not_vertex M hn _ t ht0 ht1 ⟨j, hy⟩)


theorem disk_arc_norm {n : ℕ} (M : FiniteSideMatching n) (i : Fin n) (t : unitInterval) :
    ‖(M.arc i t).val‖ = 1 := Circle.norm_coe _

theorem boundary_arc_cover (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (x : Complex.ClosedUnitDisc) (hx : ‖x.val‖ = 1) :
    ∃ i : Corner p b, ∃ t : unitInterval, (matching p b).arc i t = x := by
  let N := (orientableBoundaryWord p b).length
  let z := (PolygonCell.closedUnitDiscHomeomorph N).symm x
  have hz : z.val ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hx
  obtain ⟨i, t, he⟩ := PolygonCell.exists_side_eq_of_mem_sphere (word_pos p b hvalid) z hz
  refine ⟨i, t, ?_⟩
  have hh := congrArg (PolygonCell.closedUnitDiscHomeomorph N) he
  dsimp only [z] at hh
  rw [PolygonCell.closedUnitDiscHomeomorph_side, Homeomorph.apply_symm_apply] at hh
  exact hh

theorem occurrence_positive_or_mate (p b : ℕ) (v : Corner p b) :
    ∃ e : Edge p b, v = position e ∨ v = (matching p b).mate (position e) := by
  rcases corner_decomposition p b v with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
  · fin_cases k
    · exact ⟨.a i, Or.inl rfl⟩
    · exact ⟨.b i, Or.inl rfl⟩
    · refine ⟨.a i, Or.inr ?_⟩
      change handleCorner p b i 2 = mate p b (handleCorner p b i 0)
      rw [mate_H]
      rfl
    · refine ⟨.b i, Or.inr ?_⟩
      change handleCorner p b i 3 = mate p b (handleCorner p b i 1)
      rw [mate_H]
      rfl
  · fin_cases k
    · exact ⟨.c j, Or.inl rfl⟩
    · exact ⟨.h j, Or.inl rfl⟩
    · refine ⟨.c j, Or.inr ?_⟩
      change B p b j 2 = mate p b (B p b j 0)
      rw [mate_B]
      rfl

theorem projected_arc_positive (p b : ℕ) (v : Corner p b) (t : unitInterval) :
    ∃ e : Edge p b, ∃ s : unitInterval,
      arc p b e s = Quot.mk (OrientableRel p b) ((matching p b).arc v t) := by
  obtain ⟨e, rfl | rfl⟩ := occurrence_positive_or_mate p b v
  · exact ⟨e, t, rfl⟩
  · by_cases hi : (matching p b).mate (position e) = position e
    · exact ⟨e, t, by rw [hi]; rfl⟩
    · refine ⟨e, unitInterval.symm t, ?_⟩
      have hr : (matching p b).relation
          ((matching p b).arc (position e) (unitInterval.symm t))
          ((matching p b).arc ((matching p b).mate (position e)) t) :=
        ⟨position e, hi, unitInterval.symm t, rfl, by rw [unitInterval.symm_symm]⟩
      exact congrArg (matchingBenchmarkHomeomorph p b) (Quot.sound hr)

theorem vertex_mem_skeleton (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (v : Vertex b) :
    vertex p b hvalid v ∈ skeleton p b :=
  ⟨_, disk_arc_norm _ _ _, rfl⟩

theorem arc_mem_skeleton (p b : ℕ) (e : Edge p b) (t : unitInterval) :
    arc p b e t ∈ skeleton p b := ⟨_, disk_arc_norm _ _ _, rfl⟩

theorem graph_cover (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Set.range (vertex p b hvalid) ∪ ⋃ e, Set.range (arc p b e) = skeleton p b := by
  apply Set.Subset.antisymm
  · rintro q (⟨v, rfl⟩ | hq)
    · exact vertex_mem_skeleton p b hvalid v
    · obtain ⟨e, t, rfl⟩ := Set.mem_iUnion.mp hq
      exact arc_mem_skeleton p b e t
  · rintro q ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := boundary_arc_cover p b hvalid x hx
    obtain ⟨e, s, he⟩ := projected_arc_positive p b i t
    exact Or.inr (Set.mem_iUnion.mpr ⟨e, s, he⟩)

/-- Fully constructed on the original quotient; all graph obligations are theorems above. -/
def graphData (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    RationalNativeGraph.Data (Model p b) (Vertex b) (Edge p b) where
  carrier := skeleton p b
  vertex := vertex p b hvalid
  arc := arc p b
  vertex_injective := vertex_injective p b hvalid
  arc_continuous := arc_continuous p b
  endpoints e := ⟨⟨start e, (arc_start p b hvalid e).symm⟩,
    ⟨finish e, (arc_finish p b hvalid e).symm⟩⟩
  fibers := arc_fibers p b hvalid
  avoids := arc_avoids_vertex p b hvalid
  cover := graph_cover p b hvalid

def edgeEquiv (p b : ℕ) : Edge p b ≃ (Fin p ⊕ Fin p) ⊕ (Fin b ⊕ Fin b) where
  toFun
    | .a i => .inl (.inl i)
    | .b i => .inl (.inr i)
    | .c j => .inr (.inl j)
    | .h j => .inr (.inr j)
  invFun
    | .inl (.inl i) => .a i
    | .inl (.inr i) => .b i
    | .inr (.inl j) => .c j
    | .inr (.inr j) => .h j
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with (i | i) | (j | j) <;> rfl

theorem vertex_card (b : ℕ) : Nat.card (Vertex b) = b + 1 := by simp [Vertex]

theorem edge_card (p b : ℕ) : Nat.card (Edge p b) = 2 * p + 2 * b := by
  rw [Nat.card_congr (edgeEquiv p b)]
  simp only [Nat.card_sum, Nat.card_fin]
  omega

/-- Genuine finite CW of the whole circle-image graph, constructed from the same Data. -/
@[instance_reducible]
def graphCW (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) : CWComplex (skeleton p b) := by
  letI := orientable_quotient_t2 p b hvalid
  let d := graphData p b hvalid
  exact FiniteNativeGraph.finiteNativeGraphCW d.carrier d.vertex d.arc
    d.vertex_injective d.arc_continuous d.endpoints d.fibers d.avoids d.cover

theorem graphCW_finite (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    @RelCWComplex.Finite (Model p b) _ (skeleton p b) ∅
      (@CWComplex.instRelCWComplex _ _ _ (graphCW p b hvalid)) := by
  have : T2Space (Model p b) := orientable_quotient_t2 p b hvalid
  let d := graphData p b hvalid
  exact FiniteNativeGraph.finiteNativeGraphCW_finite d.carrier d.vertex d.arc
    d.vertex_injective d.arc_continuous d.endpoints d.fibers d.avoids d.cover

theorem graphCW_no_higher (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (n : ℕ) (hn : 2 ≤ n) :
    IsEmpty ((graphCW p b hvalid).cell n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  change IsEmpty PEmpty
  infer_instance

theorem graphCW_card (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Nat.card ((graphCW p b hvalid).cell 0) = b + 1 ∧
      Nat.card ((graphCW p b hvalid).cell 1) = 2 * p + 2 * b :=
  ⟨vertex_card b, edge_card p b⟩

theorem graphCW_native (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (t : unitInterval) :
    (graphCW p b hvalid).map 1 e ![2 * (t : ℝ) - 1] = arc p b e t := by
  have : T2Space (Model p b) := orientable_quotient_t2 p b hvalid
  let d := graphData p b hvalid
  exact FiniteNativeGraph.finiteNativeGraphCW_native d.carrier d.vertex d.arc
    d.vertex_injective d.arc_continuous d.endpoints d.fibers d.avoids d.cover e t

end WP.Topology.CanonicalOrientableEuler
