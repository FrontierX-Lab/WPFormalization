import Papers.WP.Proof.Topology.CanonicalOrientableCorners
import Papers.WP.Proof.Geometry.FiniteSideMatchingRealization
import Vendor.SurfaceClassification.CanonicalGeneratorMaps
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
The Hausdorff criterion below is proved for compact Hausdorff carriers.  Its use for the
actual disk quotient requires a separate proof that the full generated relation is closed.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Topology

namespace WP.Topology.CanonicalOrientableBoundary

/-- A closed equivalence relation on a compact Hausdorff carrier has a Hausdorff quotient. -/
theorem quotient_t2_of_closed {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (r : Setoid X) (hr : IsClosed {z : X × X | r z.1 z.2}) : T2Space (Quotient r) := by
  let q : X → Quotient r := Quotient.mk'
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hclosed : IsClosedMap q := by
    intro s hs
    apply hq.isClosed_preimage.mp
    have he : q ⁻¹' (q '' s) = Prod.fst '' ({z : X × X | r z.1 z.2} ∩ Prod.snd ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        exact ⟨(x, y), ⟨r.symm (Quotient.exact he), hy⟩, rfl⟩
      · rintro ⟨⟨a, y⟩, ⟨hrel, hy⟩, rfl⟩
        exact ⟨y, hy, Quotient.sound (r.symm hrel)⟩
    rw [he]
    exact ((hr.inter (hs.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
  constructor
  intro a b hab
  let A : Set X := q ⁻¹' {a}
  let B : Set X := q ⁻¹' {b}
  have hA : IsClosed A := by
    obtain ⟨x, rfl⟩ := hq.surjective a
    have he : A = {y | r y x} := by ext y; exact Quotient.eq_iff_equiv
    rw [he]
    exact hr.preimage (continuous_id.prodMk continuous_const)
  have hB : IsClosed B := by
    obtain ⟨x, rfl⟩ := hq.surjective b
    have he : B = {y | r y x} := by ext y; exact Quotient.eq_iff_equiv
    rw [he]
    exact hr.preimage (continuous_id.prodMk continuous_const)
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    exact hab (hxa.symm.trans hxb)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hA.isCompact hB.isCompact hd
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hclosed _ hU.isClosed_compl).isOpen_compl,
    (hclosed _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, hxa⟩
    exact hx (hAU hxa)
  · rintro ⟨x, hx, hxb⟩
    exact hx (hBV hxb)
  · apply Set.disjoint_left.mpr
    intro c hcU hcV
    obtain ⟨x, rfl⟩ := hq.surjective c
    have hxU : x ∈ U := by by_contra hx; exact hcU ⟨x, hx, rfl⟩
    have hxV : x ∈ V := by by_contra hx; exact hcV ⟨x, hx, rfl⟩
    exact Set.disjoint_left.mp hUV hxU hxV

/-- The exact endpoint-or-equality fiber of uniform cyclic arcs. -/
def ArcFiber {n : ℕ} (i : Fin n) (s : unitInterval) (j : Fin n) (t : unitInterval) : Prop :=
  (i = j ∧ s = t) ∨
    (s = 1 ∧ t = 0 ∧ finRotate n i = j) ∨
    (s = 0 ∧ t = 1 ∧ finRotate n j = i)

private theorem fiber_of_coordinate_eq {n : ℕ} (i j : Fin n) (s t : unitInterval)
    (h : (i.val : ℝ) + (s : ℝ) = (j.val : ℝ) + (t : ℝ)) : ArcFiber i s j t := by
  have hs0 := s.property.1
  have hs1 := s.property.2
  have ht0 := t.property.1
  have ht1 := t.property.2
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · have hijR : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    have hs : s = 1 := Subtype.ext (show (s : ℝ) = 1 by linarith)
    have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith)
    have hjR : (j.val : ℝ) = i.val + 1 := by linarith
    have hj : j.val = i.val + 1 := by exact_mod_cast hjR
    refine Or.inr (Or.inl ⟨hs, ht, ?_⟩)
    apply Fin.ext
    simp only [finRotate_apply, Fin.val_add, Fin.val_one']
    rw [Nat.add_mod_mod, ← hj, Nat.mod_eq_of_lt j.isLt]
  · have hijR : (i.val : ℝ) = j.val := by exact_mod_cast hij
    exact Or.inl ⟨Fin.ext hij, Subtype.ext (by linarith)⟩
  · have hijR : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hij
    have hs : s = 0 := Subtype.ext (show (s : ℝ) = 0 by linarith)
    have ht : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith)
    have hiR : (i.val : ℝ) = j.val + 1 := by linarith
    have hi : i.val = j.val + 1 := by exact_mod_cast hiR
    refine Or.inr (Or.inr ⟨hs, ht, ?_⟩)
    apply Fin.ext
    simp only [finRotate_apply, Fin.val_add, Fin.val_one']
    rw [Nat.add_mod_mod, ← hi, Nat.mod_eq_of_lt i.isLt]


open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.PartialMatchingClassification

private theorem boundary_coordinate_eq {a b : ℝ}
    (h : Complex.ClosedUnitDisc.bdyPtOfReal a = Complex.ClosedUnitDisc.bdyPtOfReal b) :
    (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) := by
  apply (AddCircle.homeomorphCircle one_ne_zero).injective
  apply Subtype.ext
  have he (r : ℝ) : (AddCircle.homeomorphCircle one_ne_zero (r : AddCircle (1 : ℝ))).val =
      (Complex.ClosedUnitDisc.bdyPtOfReal r).val := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    rfl
  rw [he, he]
  exact congrArg Subtype.val h

private theorem fiber_of_coordinate_endpoints {n : ℕ} (i j : Fin n) (s t : unitInterval)
    (hi : (i.val : ℝ) + (s : ℝ) = n) (hj : (j.val : ℝ) + (t : ℝ) = 0) :
    ArcFiber i s j t := by
  have hiR : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hs0 := s.property.1
  have hs1 := s.property.2
  have ht0 := t.property.1
  have hj0 : (0 : ℝ) ≤ j.val := by positivity
  have hs : s = 1 := Subtype.ext (show (s : ℝ) = 1 by linarith)
  have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith)
  have hjR : (j.val : ℝ) = 0 := by linarith
  have hj' : j.val = 0 := by exact_mod_cast hjR
  have hiR' : (i.val : ℝ) + 1 = n := by linarith
  have hi' : i.val + 1 = n := by exact_mod_cast hiR'
  refine Or.inr (Or.inl ⟨hs, ht, ?_⟩)
  apply Fin.ext
  simp only [finRotate_apply, Fin.val_add, Fin.val_one']
  rw [Nat.add_mod_mod, hi', Nat.mod_self, hj']

private theorem ArcFiber.symm {n : ℕ} {i j : Fin n} {s t : unitInterval}
    (h : ArcFiber i s j t) : ArcFiber j t i s := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hs, ht, hn⟩ | ⟨hs, ht, hn⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨ht, hs, hn⟩)
  · exact Or.inr (Or.inl ⟨ht, hs, hn⟩)

theorem arc_join {n : ℕ} (M : FiniteSideMatching n) (i : Fin n) :
    M.arc i 1 = M.arc (finRotate n i) 0 := by
  unfold FiniteSideMatching.arc
  rw [← PolygonCell.closedUnitDiscHomeomorph_side,
    ← PolygonCell.closedUnitDiscHomeomorph_side]
  rw [PolygonCell.side_one_eq_rotate_zero]

/-- Actual disk arcs overlap exactly at the prescribed cyclic endpoints. -/
theorem arc_eq_iff {n : ℕ} (M : FiniteSideMatching n) (hn : 0 < n)
    (i j : Fin n) (s t : unitInterval) : M.arc i s = M.arc j t ↔ ArcFiber i s j t := by
  constructor
  · intro h
    have hcircle := boundary_coordinate_eq h
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    let a : ℝ := ((i.val : ℝ) + (s : ℝ)) / (n : ℝ)
    let b : ℝ := ((j.val : ℝ) + (t : ℝ)) / (n : ℝ)
    have hs0 := s.property.1
    have hs1 := s.property.2
    have ht0 := t.property.1
    have ht1 := t.property.2
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hj : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have ha0 : 0 ≤ a := div_nonneg (by positivity) hnR.le
    have hb0 : 0 ≤ b := div_nonneg (by positivity) hnR.le
    have ha1 : a ≤ 1 := (div_le_one hnR).2 (by linarith)
    have hb1 : b ≤ 1 := (div_le_one hnR).2 (by linarith)
    have hab : ((a - b : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr hcircle
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hab
    have hkR : (k : ℝ) = a - b := by simpa only [zsmul_eq_mul, mul_one] using hk
    have hklo : (-1 : ℤ) ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ k by linarith)
    have hkhi : k ≤ (1 : ℤ) := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith)
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have ha : a = 0 := by norm_num at hkR; linarith
      have hb : b = 1 := by norm_num at hkR; linarith
      apply ArcFiber.symm
      apply fiber_of_coordinate_endpoints j i t s
      · exact (div_eq_one_iff_eq hnR.ne').mp hb
      · exact (div_eq_zero_iff).mp ha |>.resolve_right hnR.ne'
    · have hab : a = b := by norm_num at hkR; linarith
      exact fiber_of_coordinate_eq i j s t ((div_left_inj' hnR.ne').mp hab)
    · have ha : a = 1 := by norm_num at hkR; linarith
      have hb : b = 0 := by norm_num at hkR; linarith
      apply fiber_of_coordinate_endpoints i j s t
      · exact (div_eq_one_iff_eq hnR.ne').mp ha
      · exact (div_eq_zero_iff).mp hb |>.resolve_right hnR.ne'
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · exact arc_join M i
    · exact (arc_join M j).symm


namespace UniformMatching

variable {n : ℕ} (M : FiniteSideMatching n)

def VertexStep (i j : Fin n) : Prop := M.mate i ≠ i ∧ j = finRotate n (M.mate i)

def VEquiv : Fin n → Fin n → Prop := Relation.EqvGen (VertexStep M)

theorem VEquiv.trans {i j k : Fin n} (h : (VEquiv M) i j) (h' : (VEquiv M) j k) :
    (VEquiv M) i k := Relation.EqvGen.trans _ _ _ h h'

def IsVertex (x : Complex.ClosedUnitDisc) : Prop := ∃ i, x = M.arc i 0

def CornerPair (x y : Complex.ClosedUnitDisc) : Prop :=
  ∃ i j, (VEquiv M) i j ∧ x = M.arc i 0 ∧ y = M.arc j 0

theorem vertex_injective (hn : 0 < n) : Function.Injective (fun i => M.arc i 0) := by
  intro i j h
  have hh := (arc_eq_iff M hn i j 0 0).mp h
  rcases hh with ⟨hij, _⟩ | ⟨h01, _, _⟩ | ⟨_, h01, _⟩
  · exact hij
  · exact False.elim (zero_ne_one h01)
  · exact False.elim (zero_ne_one h01)

theorem vertex_arc_iff (hn : 0 < n) (v i : Fin n) (t : unitInterval) :
    M.arc v 0 = M.arc i t ↔ (t = 0 ∧ v = i) ∨ (t = 1 ∧ v = finRotate n i) := by
  rw [arc_eq_iff M hn]
  constructor
  · rintro (⟨hvi, h0t⟩ | ⟨h01, _, _⟩ | ⟨_, ht1, hiv⟩)
    · exact Or.inl ⟨h0t.symm, hvi⟩
    · exact False.elim (zero_ne_one h01)
    · exact Or.inr ⟨ht1, hiv.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

theorem relation_symm {x y : Complex.ClosedUnitDisc} (h : M.relation x y) :
    M.relation y x := by
  obtain ⟨i, hi, t, rfl, rfl⟩ := h
  refine ⟨M.mate i, ?_, unitInterval.symm t, rfl, ?_⟩
  · rw [M.involutive i]
    exact Ne.symm hi
  · rw [M.involutive i, unitInterval.symm_symm]

theorem CornerPair.symm {x y : Complex.ClosedUnitDisc} (h : (CornerPair M) x y) :
    (CornerPair M) y x := by
  obtain ⟨i, j, hij, rfl, rfl⟩ := h
  exact ⟨j, i, hij.symm, rfl, rfl⟩

theorem CornerPair.trans (hn : 0 < n) {x y z : Complex.ClosedUnitDisc}
    (h : (CornerPair M) x y) (h' : (CornerPair M) y z) : (CornerPair M) x z := by
  obtain ⟨i, j, hij, rfl, rfl⟩ := h
  obtain ⟨k, l, hkl, he, rfl⟩ := h'
  have hjk := vertex_injective M hn he
  subst k
  exact ⟨i, l, VEquiv.trans M hij hkl, rfl, rfl⟩

theorem relation_at_vertex (hn : 0 < n) {x y : Complex.ClosedUnitDisc}
    (h : M.relation x y) (hx : (IsVertex M) x) : (CornerPair M) x y := by
  obtain ⟨i, hi, t, rfl, rfl⟩ := h
  obtain ⟨v, hv⟩ := hx
  rcases (vertex_arc_iff M hn v i t).mp hv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨v, finRotate n (M.mate v), Relation.EqvGen.rel _ _ ⟨hi, rfl⟩, rfl, ?_⟩
    rw [unitInterval.symm_zero, arc_join]
  · refine ⟨finRotate n i, M.mate i, ?_, arc_join M i, ?_⟩
    · apply Relation.EqvGen.symm
      apply Relation.EqvGen.rel
      refine ⟨?_, ?_⟩
      · rw [M.involutive i]
        exact Ne.symm hi
      · rw [M.involutive i]
    · rw [unitInterval.symm_one]

theorem relation_cancel_off_vertices (hn : 0 < n) {x y z : Complex.ClosedUnitDisc}
    (h : M.relation x y) (h' : M.relation y z) (hy : ¬(IsVertex M) y) : x = z := by
  obtain ⟨i, hi, s, rfl, rfl⟩ := h
  obtain ⟨j, _hj, t, he, rfl⟩ := h'
  rcases (arc_eq_iff M hn (M.mate i) j (unitInterval.symm s) t).mp he with
      ⟨hij, hst⟩ | ⟨hs, _ht, _hij⟩ | ⟨hs, _ht, _hij⟩
  · rw [← hij, ← hst, M.involutive i, unitInterval.symm_symm]
  · exact False.elim (hy ⟨finRotate n (M.mate i), by rw [hs, arc_join]⟩)
  · exact False.elim (hy ⟨M.mate i, by rw [hs]⟩)

/-- Explicit full generated relation: equality, a single seam, or a chain of true corners. -/
def NormalRelation (x y : Complex.ClosedUnitDisc) : Prop :=
  x = y ∨ M.relation x y ∨ (CornerPair M) x y

theorem normalRelation_symm {x y : Complex.ClosedUnitDisc} (h : (NormalRelation M) x y) :
    (NormalRelation M) y x := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl (relation_symm M h))
  · exact Or.inr (Or.inr (CornerPair.symm M h))

theorem normalRelation_trans (hn : 0 < n) {x y z : Complex.ClosedUnitDisc}
    (h : (NormalRelation M) x y) (h' : (NormalRelation M) y z) : (NormalRelation M) x z := by
  rcases h with rfl | h | h
  · exact h'
  · rcases h' with rfl | h' | h'
    · exact Or.inr (Or.inl h)
    · by_cases hy : (IsVertex M) y
      · exact Or.inr (Or.inr (CornerPair.trans M hn
          (CornerPair.symm M (relation_at_vertex M hn (relation_symm M h) hy))
          (relation_at_vertex M hn h' hy)))
      · exact Or.inl (relation_cancel_off_vertices M hn h h' hy)
    · obtain ⟨i, j, hij, hy, hz⟩ := h'
      have hc := relation_at_vertex M hn (relation_symm M h) ⟨i, hy⟩
      exact Or.inr (Or.inr (CornerPair.trans M hn (CornerPair.symm M hc)
        ⟨i, j, hij, hy, hz⟩))
  · rcases h' with rfl | h' | h'
    · exact Or.inr (Or.inr h)
    · obtain ⟨i, j, hij, hx, hy⟩ := h
      exact Or.inr (Or.inr (CornerPair.trans M hn ⟨i, j, hij, hx, hy⟩
        (relation_at_vertex M hn h' ⟨j, hy⟩)))
    · exact Or.inr (Or.inr (CornerPair.trans M hn h h'))

theorem vertexStep_eqvGen {i j : Fin n} (h : (VertexStep M) i j) :
    Relation.EqvGen M.relation (M.arc i 0) (M.arc j 0) := by
  obtain ⟨hi, rfl⟩ := h
  apply Relation.EqvGen.rel
  refine ⟨i, hi, 0, rfl, ?_⟩
  rw [unitInterval.symm_zero, arc_join]

theorem cornerPair_eqvGen {x y : Complex.ClosedUnitDisc} (h : (CornerPair M) x y) :
    Relation.EqvGen M.relation x y := by
  obtain ⟨i, j, hij, rfl, rfl⟩ := h
  induction hij with
  | rel _ _ hs => exact vertexStep_eqvGen M hs
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hi hj => exact Relation.EqvGen.trans _ _ _ hi hj

theorem eqvGen_iff_normal (hn : 0 < n) (x y : Complex.ClosedUnitDisc) :
    Relation.EqvGen M.relation x y ↔ (NormalRelation M) x y := by
  constructor
  · intro h
    induction h with
    | rel _ _ hs => exact Or.inr (Or.inl hs)
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => exact normalRelation_symm M ih
    | trans _ _ _ _ _ hi hj => exact normalRelation_trans M hn hi hj
  · rintro (rfl | h | h)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h
    · exact cornerPair_eqvGen M h


theorem eqvGen_vertices_iff (hn : 0 < n) (i j : Fin n) :
    Relation.EqvGen M.relation (M.arc i 0) (M.arc j 0) ↔ (VEquiv M) i j := by
  rw [eqvGen_iff_normal M hn]
  constructor
  · rintro (he | hr | hc)
    · have hij := vertex_injective M hn he
      subst j
      exact Relation.EqvGen.refl _
    · obtain ⟨u, v, huv, hi, hj⟩ := relation_at_vertex M hn hr ⟨i, rfl⟩
      have hiu := vertex_injective M hn hi
      have hjv := vertex_injective M hn hj
      simpa only [hiu, hjv] using huv
    · obtain ⟨u, v, huv, hi, hj⟩ := hc
      have hiu := vertex_injective M hn hi
      have hjv := vertex_injective M hn hj
      simpa only [hiu, hjv] using huv
  · intro h
    exact Or.inr (Or.inr ⟨i, j, h, rfl, rfl⟩)

theorem continuous_arc (i : Fin n) : Continuous (M.arc i) := by
  have h := (PolygonCell.closedUnitDiscHomeomorph n).continuous.comp
    (PolygonCell.side i).continuous
  change Continuous (fun t : unitInterval =>
    Complex.ClosedUnitDisc.bdyPtOfReal (((i.val : ℝ) + t) / n))
  simpa only [Function.comp_def, PolygonCell.closedUnitDiscHomeomorph_side] using h

theorem relation_closed : IsClosed {z : Complex.ClosedUnitDisc × Complex.ClosedUnitDisc |
    M.relation z.1 z.2} := by
  have hc (i : Fin n) : IsClosed {z : Complex.ClosedUnitDisc × Complex.ClosedUnitDisc |
      M.mate i ≠ i ∧ ∃ t : unitInterval,
        z.1 = M.arc i t ∧ z.2 = M.arc (M.mate i) (unitInterval.symm t)} := by
    by_cases hi : M.mate i = i
    · simpa only [hi, ne_eq, not_true_eq_false, false_and, ofPred_false] using isClosed_empty
    · have hmap : Continuous (fun t : unitInterval =>
          (M.arc i t, M.arc (M.mate i) (unitInterval.symm t))) :=
        (continuous_arc M i).prodMk ((continuous_arc M (M.mate i)).comp
          unitInterval.continuous_symm)
      have he : {z : Complex.ClosedUnitDisc × Complex.ClosedUnitDisc |
          M.mate i ≠ i ∧ ∃ t : unitInterval,
            z.1 = M.arc i t ∧ z.2 = M.arc (M.mate i) (unitInterval.symm t)} =
          Set.range (fun t : unitInterval =>
            (M.arc i t, M.arc (M.mate i) (unitInterval.symm t))) := by
        ext z
        constructor
        · rintro ⟨_, t, ha, hb⟩
          exact ⟨t, Prod.ext ha.symm hb.symm⟩
        · rintro ⟨t, he⟩
          exact ⟨hi, t, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
      rw [he]
      exact isCompact_range hmap |>.isClosed
  have he : {z : Complex.ClosedUnitDisc × Complex.ClosedUnitDisc | M.relation z.1 z.2} =
      ⋃ i : Fin n, {z | M.mate i ≠ i ∧ ∃ t : unitInterval,
        z.1 = M.arc i t ∧ z.2 = M.arc (M.mate i) (unitInterval.symm t)} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, FiniteSideMatching.relation]
  rw [he]
  exact isClosed_iUnion_of_finite hc

theorem cornerPair_closed : IsClosed {z : Complex.ClosedUnitDisc × Complex.ClosedUnitDisc |
    (CornerPair M) z.1 z.2} := by
  have hc (i j : Fin n) : IsClosed {z : Complex.ClosedUnitDisc × Complex.ClosedUnitDisc |
      (VEquiv M) i j ∧ z.1 = M.arc i 0 ∧ z.2 = M.arc j 0} := by
    by_cases hij : (VEquiv M) i j
    · simp only [hij, true_and]
      exact (isClosed_eq continuous_fst continuous_const).inter
        (isClosed_eq continuous_snd continuous_const)
    · simpa only [hij, false_and, ofPred_false] using isClosed_empty
  have he : {z : Complex.ClosedUnitDisc × Complex.ClosedUnitDisc | (CornerPair M) z.1 z.2} =
      ⋃ i : Fin n, ⋃ j : Fin n, {z | (VEquiv M) i j ∧ z.1 = M.arc i 0 ∧ z.2 = M.arc j 0} := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, CornerPair]
  rw [he]
  exact isClosed_iUnion_of_finite (fun i => isClosed_iUnion_of_finite (hc i))

/-- Closedness is established for the full EqvGen, including all multiply incident corners. -/
theorem eqvGen_closed (hn : 0 < n) :
    IsClosed {z : Complex.ClosedUnitDisc × Complex.ClosedUnitDisc |
      Relation.EqvGen M.relation z.1 z.2} := by
  have he : {z : Complex.ClosedUnitDisc × Complex.ClosedUnitDisc |
        Relation.EqvGen M.relation z.1 z.2} =
      {z | z.1 = z.2} ∪ {z | M.relation z.1 z.2} ∪ {z | (CornerPair M) z.1 z.2} := by
    ext z
    simp only [mem_ofPred_eq, mem_union, eqvGen_iff_normal M hn, NormalRelation]
    tauto
  rw [he]
  exact (isClosed_diagonal.union (relation_closed M)).union (cornerPair_closed M)

/-- Supplied on the actual disk model, with no auxiliary Hausdorff premise. -/
theorem quotient_t2 (hn : 0 < n) : T2Space (Quot M.relation) := by
  have : T2Space (Quotient (Relation.EqvGen.setoid M.relation)) :=
    quotient_t2_of_closed (Relation.EqvGen.setoid M.relation) (eqvGen_closed M hn)
  exact (quotEqvGenHomeomorph M.relation).symm.t2Space

end UniformMatching

end WP.Topology.CanonicalOrientableBoundary
