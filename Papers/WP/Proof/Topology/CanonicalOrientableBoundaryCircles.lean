import Papers.WP.Proof.Topology.CanonicalOrientableQuotientSeparation
import Vendor.SurfaceClassification.FiniteCyclicSphereRealization
import Papers.WP.Proof.Geometry.CyclicArcCircle
import Mathlib.Topology.Connected.Clopen

/-! True corner fibers and free h_j arcs in the original standard orientable disk quotient. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex NormalForm
open WP.Topology.PartialMatchingClassification
open Set _root_.Topology UniformMatching

private theorem next_H0 (p b : ℕ) (i : Fin p) : next (H p b i 0) = H p b i 1 :=
  next_H_inner p b i (0 : Fin 3)

private theorem next_H1 (p b : ℕ) (i : Fin p) : next (H p b i 1) = H p b i 2 :=
  next_H_inner p b i (1 : Fin 3)

private theorem next_H2 (p b : ℕ) (i : Fin p) : next (H p b i 2) = H p b i 3 :=
  next_H_inner p b i (2 : Fin 3)

private theorem next_B0 (p b : ℕ) (j : Fin b) : next (B p b j 0) = B p b j 1 :=
  next_B_inner p b j (0 : Fin 2)

private theorem next_B1 (p b : ℕ) (j : Fin b) : next (B p b j 1) = B p b j 2 :=
  next_B_inner p b j (1 : Fin 2)

private theorem matching_mate (p b : ℕ) (i : Corner p b) :
    (matching p b).mate i = mate p b i := rfl

private theorem genericStep_corner {p b : ℕ} {v w : Corner p b}
    (h : VertexStep (matching p b) v w) : CornerEquivalent p b v w := by
  obtain ⟨hne, rfl⟩ := h
  rw [matching_mate]
  rw [← next_eq_finRotate]
  rcases corner_decomposition p b v with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
  · rw [mate_H]
    fin_cases k
    · change CornerEquivalent p b (H p b i 0) (next (H p b i 2))
      rw [next_H2]
      exact Relation.EqvGen.rel _ _ (.aStart i)
    · exact Relation.EqvGen.rel _ _ (.bStart i)
    · change CornerEquivalent p b (H p b i 2) (next (H p b i 0))
      rw [next_H0]
      exact (Relation.EqvGen.rel _ _ (CornerStep.aFinish i)).symm
    · change CornerEquivalent p b (H p b i 3) (next (H p b i 1))
      rw [next_H1]
      exact (Relation.EqvGen.rel _ _ (CornerStep.bFinish i)).symm
  · rw [mate_B]
    fin_cases k
    · exact Relation.EqvGen.rel _ _ (.cStart j)
    · exact False.elim (hne (by rw [matching_mate, mate_B]; rfl))
    · change CornerEquivalent p b (B p b j 2) (next (B p b j 0))
      rw [next_B0]
      exact (Relation.EqvGen.rel _ _ (CornerStep.cFinish j)).symm

private theorem step_generic {p b : ℕ} {v w : Corner p b} (h : CornerStep p b v w) :
    VEquiv (matching p b) v w := by
  have hH (i : Fin p) (k : Fin 4) :
      VEquiv (matching p b) (H p b i k) (next (mate p b (H p b i k))) := by
    apply Relation.EqvGen.rel
    refine ⟨?_, (next_eq_finRotate _).trans (congrArg _ (matching_mate p b _).symm)⟩
    rw [matching_mate, mate_H]
    intro he
    have hv := congrArg Fin.val he
    simp only [H, orientableHandlePosition_val] at hv
    fin_cases k <;> norm_num at hv
  have hB (j : Fin b) (k : Fin 3) (hk : k ≠ 1) :
      VEquiv (matching p b) (B p b j k) (next (mate p b (B p b j k))) := by
    apply Relation.EqvGen.rel
    refine ⟨?_, (next_eq_finRotate _).trans (congrArg _ (matching_mate p b _).symm)⟩
    rw [matching_mate, mate_B]
    intro he
    have hv := congrArg Fin.val he
    simp only [B, orientableBoundaryPosition_val] at hv
    fin_cases k <;> norm_num at hv
    exact hk rfl
  cases h with
  | aStart i =>
      have hh := hH i 0
      rw [mate_H] at hh
      change VEquiv (matching p b) (H p b i 0) (next (H p b i 2)) at hh
      rwa [next_H2] at hh
  | aFinish i =>
      have hh := hH i 2
      rw [mate_H] at hh
      change VEquiv (matching p b) (H p b i 2) (next (H p b i 0)) at hh
      rw [next_H0] at hh
      exact hh.symm
  | bStart i =>
      have hh := hH i 1
      rw [mate_H] at hh
      exact hh
  | bFinish i =>
      have hh := hH i 3
      rw [mate_H] at hh
      change VEquiv (matching p b) (H p b i 3) (next (H p b i 1)) at hh
      rw [next_H1] at hh
      exact hh.symm
  | cStart j =>
      have hh := hB j 0 (by decide)
      rw [mate_B] at hh
      exact hh
  | cFinish j =>
      have hh := hB j 2 (by decide)
      rw [mate_B] at hh
      change VEquiv (matching p b) (B p b j 2) (next (B p b j 0)) at hh
      rw [next_B0] at hh
      exact hh.symm

theorem matching_corner_iff (p b : ℕ) (v w : Corner p b) :
    VEquiv (matching p b) v w ↔ CornerEquivalent p b v w := by
  constructor
  · intro h
    induction h with
    | rel _ _ hs => exact genericStep_corner hs
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hi hj => exact CornerEquivalent.trans hi hj
  · intro h
    induction h with
    | rel _ _ hs => exact step_generic hs
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hi hj => exact Relation.EqvGen.trans _ _ _ hi hj

/-- Actual corner points in the closed disk have exactly the computed b+1 quotient classes. -/
theorem matching_corner_fibers (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (v w : Corner p b) :
    Quot.mk (matching p b).relation ((matching p b).arc v 0) =
      Quot.mk _ ((matching p b).arc w 0) ↔ label p b v = label p b w := by
  constructor
  · intro h
    exact (corner_equiv_iff_label p b hvalid v w).mp
      ((matching_corner_iff p b v w).mp
        ((eqvGen_vertices_iff (matching p b) (word_pos p b hvalid) v w).mp
          (Quot.eqvGen_exact h)))
  · intro h
    exact Quot.eqvGen_sound ((eqvGen_vertices_iff (matching p b) (word_pos p b hvalid) v w).mpr
      ((matching_corner_iff p b v w).mpr ((corner_equiv_iff_label p b hvalid v w).mpr h)))

private theorem matching_relation_to_eval {p b : ℕ} {x y : Complex.ClosedUnitDisc}
    (h : (matching p b).relation x y) : Relation.EqvGen (OrientableRel p b) x y := by
  obtain ⟨v, hne, t, rfl, rfl⟩ := h
  rw [matching_mate]
  have ha (i : Fin p) (s : unitInterval) := orientableCarrier_handle_a_eqvGen (n := b) i s
  have hb (i : Fin p) (s : unitInterval) := orientableCarrier_handle_b_eqvGen (n := b) i s
  have hc (j : Fin b) (s : unitInterval) := orientableCarrier_boundary_c_eqvGen (p := p) j s
  simp only [orientableCarrier_occurrencePoint] at ha hb hc
  change ∀ i t, Relation.EqvGen (OrientableRel p b)
    ((matching p b).arc (H p b i 0) t)
    ((matching p b).arc (H p b i 2) (unitInterval.symm t)) at ha
  change ∀ i t, Relation.EqvGen (OrientableRel p b)
    ((matching p b).arc (H p b i 1) t)
    ((matching p b).arc (H p b i 3) (unitInterval.symm t)) at hb
  change ∀ j t, Relation.EqvGen (OrientableRel p b)
    ((matching p b).arc (B p b j 0) t)
    ((matching p b).arc (B p b j 2) (unitInterval.symm t)) at hc
  rcases corner_decomposition p b v with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
  · rw [mate_H]
    fin_cases k
    · exact ha i t
    · exact hb i t
    · change Relation.EqvGen _ ((matching p b).arc (H p b i 2) t)
        ((matching p b).arc (H p b i 0) (unitInterval.symm t))
      simpa only [unitInterval.symm_symm] using (ha i (unitInterval.symm t)).symm
    · change Relation.EqvGen _ ((matching p b).arc (H p b i 3) t)
        ((matching p b).arc (H p b i 1) (unitInterval.symm t))
      simpa only [unitInterval.symm_symm] using (hb i (unitInterval.symm t)).symm
  · rw [mate_B]
    fin_cases k
    · exact hc j t
    · exact False.elim (hne (by rw [matching_mate, mate_B]; rfl))
    · change Relation.EqvGen _ ((matching p b).arc (B p b j 2) t)
        ((matching p b).arc (B p b j 0) (unitInterval.symm t))
      simpa only [unitInterval.symm_symm] using (hc j (unitInterval.symm t)).symm


private theorem handle_mate_ne (p b : ℕ) (i : Fin p) (k : Fin 4) :
    (matching p b).mate (H p b i k) ≠ H p b i k := by
  rw [matching_mate, mate_H]
  intro he
  have hv := congrArg Fin.val he
  simp only [H, orientableHandlePosition_val] at hv
  fin_cases k <;> norm_num at hv

private theorem boundary_mate_ne (p b : ℕ) (j : Fin b) :
    (matching p b).mate (B p b j 0) ≠ B p b j 0 := by
  rw [matching_mate, mate_B]
  intro he
  have hv := congrArg Fin.val he
  simp only [B, orientableBoundaryPosition_val] at hv
  norm_num at hv

private theorem seam_a (p b : ℕ) (i : Fin p) (t : unitInterval) :
    Relation.EqvGen (matching p b).relation
      ((matching p b).arc (H p b i 0) t)
      ((matching p b).arc (H p b i 2) (unitInterval.symm t)) := by
  apply Relation.EqvGen.rel
  refine ⟨H p b i 0, handle_mate_ne p b i 0, t, rfl, ?_⟩
  rw [matching_mate, mate_H]
  rfl

private theorem seam_b (p b : ℕ) (i : Fin p) (t : unitInterval) :
    Relation.EqvGen (matching p b).relation
      ((matching p b).arc (H p b i 1) t)
      ((matching p b).arc (H p b i 3) (unitInterval.symm t)) := by
  apply Relation.EqvGen.rel
  refine ⟨H p b i 1, handle_mate_ne p b i 1, t, rfl, ?_⟩
  rw [matching_mate, mate_H]
  rfl

private theorem seam_c (p b : ℕ) (j : Fin b) (t : unitInterval) :
    Relation.EqvGen (matching p b).relation
      ((matching p b).arc (B p b j 0) t)
      ((matching p b).arc (B p b j 2) (unitInterval.symm t)) := by
  apply Relation.EqvGen.rel
  refine ⟨B p b j 0, boundary_mate_ne p b j, t, rfl, ?_⟩
  rw [matching_mate, mate_B]
  rfl

private theorem eval_relation_to_matching {p b : ℕ} {x y : Complex.ClosedUnitDisc}
    (h : OrientableRel p b x y) : Relation.EqvGen (matching p b).relation x y := by
  cases h with
  | a t i =>
      rw [← orientableCarrier_handle_a_pos i t, ← orientableCarrier_handle_a_neg i t,
        orientableCarrier_occurrencePoint, orientableCarrier_occurrencePoint]
      exact seam_a p b i t
  | b t i =>
      rw [← orientableCarrier_handle_b_pos i t, ← orientableCarrier_handle_b_neg i t,
        orientableCarrier_occurrencePoint, orientableCarrier_occurrencePoint]
      exact seam_b p b i t
  | c t j =>
      have hs := orientableBoundary_trustedSource_eq_carrier_c_neg (p := p) (Fin.rev j) t
      have ht := orientableBoundary_trustedTarget_eq_carrier_c_pos (p := p) (Fin.rev j) t
      simp only [Fin.rev_rev] at hs ht
      rw [hs, ht, orientableCarrier_occurrencePoint, orientableCarrier_occurrencePoint]
      exact (seam_c p b (Fin.rev j) t).symm

/-- The comparison uses the original disk point and original side parameter in both directions. -/
def matchingBenchmarkHomeomorph (p b : ℕ) :
    Quot (matching p b).relation ≃ₜ Quot (OrientableRel p b) :=
  (quotEqvGenHomeomorph (matching p b).relation).trans
    (eqvGenQuotientCongrRawOfGeneratorMaps (Homeomorph.refl _)
      (fun _ _ h => matching_relation_to_eval h) (fun _ _ h => eval_relation_to_matching h))

@[simp]
theorem matchingBenchmarkHomeomorph_mk (p b : ℕ) (x : Complex.ClosedUnitDisc) :
    matchingBenchmarkHomeomorph p b (Quot.mk _ x) = Quot.mk (OrientableRel p b) x := rfl

/-- Hausdorffness is provided on the exact original representative, not a substitute model. -/
theorem orientable_quotient_t2 (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    T2Space (Quot (OrientableRel p b)) := by
  have : T2Space (Quot (matching p b).relation) := quotient_t2 _ (word_pos p b hvalid)
  exact (matchingBenchmarkHomeomorph p b).t2Space

/-- The actual projected corner in the original orientable standard representative. -/
def cornerPoint (p b : ℕ) (v : Corner p b) : Quot (OrientableRel p b) :=
  Quot.mk _ ((matching p b).arc v 0)

theorem cornerPoint_eq_iff (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (v w : Corner p b) :
    cornerPoint p b v = cornerPoint p b w ↔ label p b v = label p b w := by
  rw [← matching_corner_fibers p b hvalid]
  change matchingBenchmarkHomeomorph p b (Quot.mk _ ((matching p b).arc v 0)) =
    matchingBenchmarkHomeomorph p b (Quot.mk _ ((matching p b).arc w 0)) ↔ _
  exact (matchingBenchmarkHomeomorph p b).injective.eq_iff

/-- Geometric corner subset, as an actual range in the original disk quotient. -/
def cornerSet (p b : ℕ) : Set (Quot (OrientableRel p b)) := Set.range (cornerPoint p b)

def geometricCornerEquiv (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    cornerSet p b ≃ Option (Fin b) := by
  let f : Option (Fin b) → cornerSet p b := fun a =>
    ⟨cornerPoint p b (representative p b hvalid a), ⟨_, rfl⟩⟩
  have hl (a : Option (Fin b)) : label p b (representative p b hvalid a) = a := by
    cases a with
    | none => exact label_base p b hvalid
    | some j => rw [representative, label_B]; rfl
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro a c he
    have he' := (cornerPoint_eq_iff p b hvalid _ _).mp (congrArg Subtype.val he)
    simpa only [hl] using he'
  · rintro ⟨x, v, rfl⟩
    refine ⟨label p b v, Subtype.ext ?_⟩
    exact (cornerPoint_eq_iff p b hvalid _ _).mpr (hl _)

theorem geometricCorner_card (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Nat.card (cornerSet p b) = b + 1 := by
  rw [Nat.card_congr (geometricCornerEquiv p b hvalid)]
  simp


/-- Only the original unpaired h_j side, projected into the original representative. -/
def freeArc (p b : ℕ) (j : Fin b) (t : unitInterval) : Quot (OrientableRel p b) :=
  Quot.mk _ ((matching p b).arc (B p b j 1) t)

/-- The same formula as the h_j occurrence of the original canonical polygon. -/
theorem freeArc_formula (p b : ℕ) (j : Fin b) (t : unitInterval) :
    freeArc p b j t = Quot.mk (OrientableRel p b)
      (Complex.ClosedUnitDisc.bdyPtOfReal
        ((4 * (p : ℝ) + 3 * (j : ℝ) + 1 + (t : ℝ)) / (4 * p + 3 * b))) := by
  change Quot.mk _ (Complex.ClosedUnitDisc.bdyPtOfReal _) = _
  rw [← orientableCarrier_occurrencePoint, orientableCarrier_boundary_h_pos]

theorem freeArc_join (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (j : Fin b) :
    freeArc p b j 1 = freeArc p b j 0 := by
  unfold freeArc
  rw [arc_join, ← next_eq_finRotate, next_B1]
  exact (cornerPoint_eq_iff p b hvalid _ _).mpr (by rw [label_B, label_B]; rfl)

def EndpointFiber (s t : unitInterval) : Prop :=
  s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)

private theorem free_relation_vertex {p b : ℕ} (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (j : Fin b) (s : unitInterval) {y : Complex.ClosedUnitDisc}
    (h : (matching p b).relation ((matching p b).arc (B p b j 1) s) y) :
    IsVertex (matching p b) ((matching p b).arc (B p b j 1) s) := by
  obtain ⟨i, hi, t, he, _hy⟩ := h
  rcases (arc_eq_iff (matching p b) (word_pos p b hvalid) (B p b j 1) i s t).mp he with
      ⟨rfl, _hst⟩ | ⟨hs, _ht, _hij⟩ | ⟨hs, _ht, _hij⟩
  · exact False.elim (hi (by rw [matching_mate, mate_B]; rfl))
  · exact ⟨finRotate _ (B p b j 1), by rw [hs, arc_join]⟩
  · exact ⟨B p b j 1, by rw [hs]⟩

private theorem free_corner_label {p b : ℕ} (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (j : Fin b) (s : unitInterval) (v : Corner p b)
    (he : (matching p b).arc (B p b j 1) s = (matching p b).arc v 0) :
    label p b v = some j ∧ (s = 0 ∨ s = 1) := by
  rcases (vertex_arc_iff (matching p b) (word_pos p b hvalid) v (B p b j 1) s).mp he.symm
    with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · exact ⟨by rw [label_B]; rfl, Or.inl hs⟩
  · rw [← next_eq_finRotate, next_B1, label_B]
    exact ⟨rfl, Or.inr hs⟩

private theorem free_cornerPair_fiber {p b : ℕ} (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (j k : Fin b) (s t : unitInterval)
    (h : CornerPair (matching p b) ((matching p b).arc (B p b j 1) s)
      ((matching p b).arc (B p b k 1) t)) : j = k ∧ EndpointFiber s t := by
  obtain ⟨v, w, hvw, hv, hw⟩ := h
  obtain ⟨hlv, hs⟩ := free_corner_label hvalid j s v hv
  obtain ⟨hlw, ht⟩ := free_corner_label hvalid k t w hw
  have he := cornerEquivalent_label p b hvalid ((matching_corner_iff p b v w).mp hvw)
  rw [hlv, hlw] at he
  refine ⟨Option.some.inj he, ?_⟩
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl rfl

private theorem free_arc_fiber {p b : ℕ} (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (j k : Fin b) (s t : unitInterval)
    (h : (matching p b).arc (B p b j 1) s = (matching p b).arc (B p b k 1) t) :
    j = k ∧ s = t := by
  rcases (arc_eq_iff (matching p b) (word_pos p b hvalid) _ _ s t).mp h with
      ⟨he, hst⟩ | ⟨_hs, _ht, he⟩ | ⟨_hs, _ht, he⟩
  · refine ⟨Fin.ext ?_, hst⟩
    have hv := congrArg Fin.val he
    simp only [B, orientableBoundaryPosition_val] at hv
    omega
  · rw [← next_eq_finRotate, next_B1] at he
    have hv := congrArg Fin.val he
    simp only [B, orientableBoundaryPosition_val] at hv
    norm_num at hv
    omega
  · rw [← next_eq_finRotate, next_B1] at he
    have hv := congrArg Fin.val he
    simp only [B, orientableBoundaryPosition_val] at hv
    norm_num at hv
    omega

/-- No different free circles meet, and each has exactly its own endpoint identification. -/
theorem freeArc_eq_iff (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (j k : Fin b) (s t : unitInterval) :
    freeArc p b j s = freeArc p b k t ↔ j = k ∧ EndpointFiber s t := by
  constructor
  · intro h
    have hq : Quot.mk (matching p b).relation ((matching p b).arc (B p b j 1) s) =
        Quot.mk _ ((matching p b).arc (B p b k 1) t) := by
      apply (matchingBenchmarkHomeomorph p b).injective
      exact h
    rcases (eqvGen_iff_normal (matching p b) (word_pos p b hvalid) _ _).mp
      (Quot.eqvGen_exact hq) with he | hr | hc
    · obtain ⟨hjk, hst⟩ := free_arc_fiber hvalid j k s t he
      exact ⟨hjk, Or.inl hst⟩
    · exact free_cornerPair_fiber hvalid j k s t
        (relation_at_vertex (matching p b) (word_pos p b hvalid) hr
          (free_relation_vertex hvalid j s hr))
    · exact free_cornerPair_fiber hvalid j k s t hc
  · rintro ⟨rfl, hst⟩
    rcases hst with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (freeArc_join p b hvalid j).symm
    · exact freeArc_join p b hvalid j


theorem continuous_freeArc (p b : ℕ) (j : Fin b) : Continuous (freeArc p b j) :=
  continuous_quot_mk.comp (continuous_arc (matching p b) (B p b j 1))

def freeCircleSet (p b : ℕ) (j : Fin b) : Set (Quot (OrientableRel p b)) :=
  Set.range (freeArc p b j)

/-- Every h_j arc really closes to an AddCircle in the original disk quotient. -/
def freeCircleHomeomorph (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (j : Fin b) :
    AddCircle (1 : ℝ) ≃ₜ freeCircleSet p b j := by
  letI := orientable_quotient_t2 p b hvalid
  let τ : Equiv.Perm (Fin 1) := 1
  have hc : τ.IsCycleOn Set.univ := Equiv.Perm.isCycleOn_one.mpr
    (by intro a _ c _; exact Subsingleton.elim a c)
  let f : Fin 1 → unitInterval → Quot (OrientableRel p b) := fun _ => freeArc p b j
  have hf : ∀ a, Continuous (f a) := fun _ => continuous_freeArc p b j
  have hj : ∀ a, f a 1 = f (τ a) 0 := fun _ => freeArc_join p b hvalid j
  have hfi : ∀ a c : Fin 1 × unitInterval, f a.1 a.2 = f c.1 c.2 →
      CyclicArcCircle.CyclicFiber τ a c := by
    intro a c he
    have hst := ((freeArc_eq_iff p b hvalid j j a.2 c.2).mp he).2
    rcases hst with he | ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact Or.inl (Prod.ext (Subsingleton.elim _ _) he)
    · exact Or.inr (Or.inr ⟨hs, ht, Subsingleton.elim _ _⟩)
    · exact Or.inr (Or.inl ⟨hs, ht, Subsingleton.elim _ _⟩)
  have he : CyclicArcCircle.arcUnion f = freeCircleSet p b j := by
    ext q
    constructor
    · intro hq
      obtain ⟨_, hq⟩ := Set.mem_iUnion.mp hq
      exact hq
    · intro hq
      exact Set.mem_iUnion.mpr ⟨0, hq⟩
  exact (CyclicArcCircle.circleArcHomeomorph τ hc 0 f hf hj hfi).trans
    (Homeomorph.setCongr he)

/-- The physical free-side projection subset in the standard model. -/
def freeSideSet (p b : ℕ) : Set (Quot (OrientableRel p b)) := ⋃ j, freeCircleSet p b j

private def freeSideCircleMap (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    (Σ _j : Fin b, AddCircle (1 : ℝ)) → freeSideSet p b := fun a =>
  ⟨(freeCircleHomeomorph p b hvalid a.1 a.2).val,
    Set.mem_iUnion.mpr ⟨a.1, (freeCircleHomeomorph p b hvalid a.1 a.2).property⟩⟩

private theorem freeSideCircleMap_continuous (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Continuous (freeSideCircleMap p b hvalid) := by
  apply continuous_sigma
  intro j
  exact (continuous_subtype_val.comp (freeCircleHomeomorph p b hvalid j).continuous).subtype_mk _

private theorem freeSideCircleMap_bijective (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Function.Bijective (freeSideCircleMap p b hvalid) := by
  constructor
  · rintro ⟨j, z⟩ ⟨k, w⟩ he
    have hv := congrArg Subtype.val he
    have hj := (freeCircleHomeomorph p b hvalid j z).property
    have hk := (freeCircleHomeomorph p b hvalid k w).property
    obtain ⟨s, hs⟩ := hj
    obtain ⟨t, ht⟩ := hk
    have hjk : j = k := ((freeArc_eq_iff p b hvalid j k s t).mp
      (hs.trans (hv.trans ht.symm))).1
    subst k
    have hzw : z = w := (freeCircleHomeomorph p b hvalid j).injective (Subtype.ext hv)
    subst w
    rfl
  · rintro ⟨q, hq⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    refine ⟨⟨j, (freeCircleHomeomorph p b hvalid j).symm ⟨q, hj⟩⟩, ?_⟩
    apply Subtype.ext
    change (freeCircleHomeomorph p b hvalid j
      ((freeCircleHomeomorph p b hvalid j).symm ⟨q, hj⟩)).val = q
    exact congrArg Subtype.val ((freeCircleHomeomorph p b hvalid j).apply_symm_apply ⟨q, hj⟩)

/-- The union of physical free sides is exactly b disjoint genuine boundary circles. -/
def freeSideHomeomorph (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    (Σ _j : Fin b, AddCircle (1 : ℝ)) ≃ₜ freeSideSet p b := by
  letI := orientable_quotient_t2 p b hvalid
  exact Equiv.toHomeomorphOfContinuousClosed
    (Equiv.ofBijective _ (freeSideCircleMap_bijective p b hvalid))
    (freeSideCircleMap_continuous p b hvalid)
    (freeSideCircleMap_continuous p b hvalid).isClosedMap

/-- Actual connected components of the free-side subspace, not a declared count field. -/
def freeSideComponentsEquiv (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    ConnectedComponents (freeSideSet p b) ≃ Fin b := by
  let e := freeSideHomeomorph p b hvalid
  let U : Fin b → Set (freeSideSet p b) := fun j =>
    e '' Set.range (@Sigma.mk (Fin b) (fun _ => AddCircle (1 : ℝ)) j)
  have hcl : ∀ j, IsClopen (U j) := fun j =>
    ⟨e.isClosedMap _ isClosed_range_sigmaMk, e.isOpenMap _ isOpen_range_sigmaMk⟩
  have hd : Pairwise (fun j k => Disjoint (U j) (U k)) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    rintro q ⟨a, ⟨z, rfl⟩, ha⟩ ⟨c, ⟨w, rfl⟩, hc⟩
    exact hjk (congrArg Sigma.fst (e.injective (ha.trans hc.symm)))
  have hu : ⋃ j, U j = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨⟨j, z⟩, rfl⟩ := e.surjective q
    exact Set.mem_iUnion.mpr ⟨j, ⟨⟨j, z⟩, ⟨z, rfl⟩, rfl⟩⟩
  have hconn : ∀ j, IsConnected (U j) := by
    intro j
    have he : U j = Set.range (fun z : AddCircle (1 : ℝ) => e ⟨j, z⟩) := by
      ext q
      constructor
      · rintro ⟨a, ⟨z, rfl⟩, rfl⟩
        exact ⟨z, rfl⟩
      · rintro ⟨z, rfl⟩
        exact ⟨⟨j, z⟩, ⟨z, rfl⟩, rfl⟩
    rw [he]
    exact isConnected_range (e.continuous.comp continuous_sigmaMk)
  exact ConnectedComponents.equivOfIsClopenOfIsConnected hcl hd hu hconn

theorem freeSideComponents_card (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Nat.card (ConnectedComponents (freeSideSet p b)) = b := by
  rw [Nat.card_congr (freeSideComponentsEquiv p b hvalid)]
  simp


/-- The spherical case uses the genuine two-monogon model, separately from the nonempty word. -/
def sphereCaseHomeomorph :
    FiniteCyclicPresentation.twoMonogonSphere.PolygonalRealization
      FiniteCyclicPresentation.twoMonogonSphere_isSurfaceValid ≃ₜ SphereRepresentative :=
  FiniteCyclicPresentation.twoMonogonSphereRepresentativeHomeomorph

theorem sphereCase_no_free_sides (e : FiniteCyclicPresentation.twoMonogonSphere.Edge) :
    ¬FiniteCyclicPresentation.twoMonogonSphere.IsBoundaryEdge e :=
  FiniteCyclicPresentation.twoMonogon_not_isBoundaryEdge e

end WP.Topology.CanonicalOrientableBoundary
