import Vendor.SurfaceClassification.CanonicalPairings
import Papers.WP.Proof.Geometry.FiniteSideMatchingPresentation

/-!
Actual signed mates and crossed endpoint relations in the canonical orientable boundary word.
Corner labels will classify this generated relation; they do not define it.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.CanonicalOrientableBoundary

open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex NormalForm
open WP.Topology.PartialMatchingClassification

abbrev Corner (p b : ℕ) := Fin (orientableBoundaryWord p b).length

abbrev H (p b : ℕ) (i : Fin p) (k : Fin 4) : Corner p b :=
  orientableHandlePosition p b i k

abbrev B (p b : ℕ) (j : Fin b) (k : Fin 3) : Corner p b :=
  orientableBoundaryPosition p b j k

theorem corner_decomposition (p b : ℕ) (v : Corner p b) :
    (∃ i : Fin p, ∃ k : Fin 4, v = H p b i k) ∨
      ∃ j : Fin b, ∃ k : Fin 3, v = B p b j k := by
  have hv : v ∈ wordEdgeOccurrences (orientableBoundaryWord p b)
      (SignedDart.edgeName ((orientableBoundaryWord p b).get v)) := by
    rw [mem_wordEdgeOccurrences]
  cases he : SignedDart.edgeName ((orientableBoundaryWord p b).get v) with
  | a i =>
      rw [he, orientableBoundaryWord_edgeOccurrences_a] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · exact Or.inl ⟨i, 0, hv⟩
      · exact Or.inl ⟨i, 2, hv⟩
  | b i =>
      rw [he, orientableBoundaryWord_edgeOccurrences_b] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · exact Or.inl ⟨i, 1, hv⟩
      · exact Or.inl ⟨i, 3, hv⟩
  | c j =>
      rw [he, orientableBoundaryWord_edgeOccurrences_c] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · exact Or.inr ⟨j, 0, hv⟩
      · exact Or.inr ⟨j, 2, hv⟩
  | h j =>
      rw [he, orientableBoundaryWord_edgeOccurrences_h] at hv
      exact Or.inr ⟨j, 1, Finset.mem_singleton.mp hv⟩

/-- The actual opposite occurrence of each signed canonical edge; h_j is left fixed. -/
def mate (p b : ℕ) (v : Corner p b) : Corner p b :=
  match (orientableBoundaryWord p b).get v with
  | .pos (.a i) => H p b i 2
  | .neg (.a i) => H p b i 0
  | .pos (.b i) => H p b i 3
  | .neg (.b i) => H p b i 1
  | .pos (.c j) => B p b j 2
  | .neg (.c j) => B p b j 0
  | .pos (.h j) => B p b j 1
  | .neg (.h j) => B p b j 1

theorem mate_H (p b : ℕ) (i : Fin p) (k : Fin 4) :
    mate p b (H p b i k) = H p b i (k + 2) := by
  unfold mate H
  rw [orientableBoundaryWord_get_handle_block]
  fin_cases k <;> rfl

theorem mate_B (p b : ℕ) (j : Fin b) (k : Fin 3) :
    mate p b (B p b j k) = B p b j k.rev := by
  unfold mate B
  rw [orientableBoundaryWord_get_boundary_block]
  fin_cases k <;> rfl

theorem mate_involutive (p b : ℕ) : Function.Involutive (mate p b) := by
  intro v
  rcases corner_decomposition p b v with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
  · fin_cases k <;> simp only [mate_H] <;> rfl
  · fin_cases k <;> simp only [mate_B] <;> rfl

/-- The same original finite side matching, obtained from its actual signed word. -/
def matching (p b : ℕ) : FiniteSideMatching (orientableBoundaryWord p b).length where
  mate := (mate_involutive p b).toPerm (mate p b)
  involutive := mate_involutive p b

/-- The actual cyclic successor of a corner. -/
def next {p b : ℕ} (v : Corner p b) : Corner p b :=
  ⟨(v.val + 1) % (orientableBoundaryWord p b).length,
    Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩

theorem next_eq_finRotate {p b : ℕ} (v : Corner p b) :
    next v = finRotate (orientableBoundaryWord p b).length v := by
  apply Fin.ext
  simp only [next, finRotate_apply, Fin.val_add, Fin.val_one']
  exact (Nat.add_mod_mod _ _ _).symm

theorem next_H_inner (p b : ℕ) (i : Fin p) (k : Fin 3) :
    next (H p b i k.castSucc) = H p b i k.succ := by
  apply Fin.ext
  simp only [next, H, orientableHandlePosition_val, Fin.val_castSucc, Fin.val_succ,
    orientableBoundaryWord_length]
  rw [Nat.mod_eq_of_lt]
  · omega
  · have hi := i.isLt
    have hk := k.isLt
    omega

theorem next_B_inner (p b : ℕ) (j : Fin b) (k : Fin 2) :
    next (B p b j k.castSucc) = B p b j k.succ := by
  apply Fin.ext
  simp only [next, B, orientableBoundaryPosition_val, Fin.val_castSucc, Fin.val_succ,
    orientableBoundaryWord_length]
  rw [Nat.mod_eq_of_lt]
  · omega
  · have hj := j.isLt
    have hk := k.isLt
    omega

/-- The endpoint pairs of the actual a_i, b_i and c_j side gluings. -/
inductive CornerStep (p b : ℕ) : Corner p b → Corner p b → Prop
  | aStart (i : Fin p) : CornerStep p b (H p b i 0) (H p b i 3)
  | aFinish (i : Fin p) : CornerStep p b (H p b i 1) (H p b i 2)
  | bStart (i : Fin p) : CornerStep p b (H p b i 1) (next (H p b i 3))
  | bFinish (i : Fin p) : CornerStep p b (H p b i 2) (H p b i 3)
  | cStart (j : Fin b) : CornerStep p b (B p b j 0) (next (B p b j 2))
  | cFinish (j : Fin b) : CornerStep p b (B p b j 1) (B p b j 2)

def CornerEquivalent (p b : ℕ) : Corner p b → Corner p b → Prop :=
  Relation.EqvGen (CornerStep p b)

theorem CornerEquivalent.trans {p b : ℕ} {u v w : Corner p b}
    (h : CornerEquivalent p b u v) (k : CornerEquivalent p b v w) :
    CornerEquivalent p b u w := Relation.EqvGen.trans _ _ _ h k

/-- The expected label, to be proved complete for the original generated relation. -/
def label (p b : ℕ) (v : Corner p b) : Option (Fin b) :=
  match (orientableBoundaryWord p b).get v with
  | .pos (.h j) => some j
  | .neg (.c j) => some j
  | _ => none

theorem label_H (p b : ℕ) (i : Fin p) (k : Fin 4) : label p b (H p b i k) = none := by
  unfold label H
  rw [orientableBoundaryWord_get_handle_block]
  fin_cases k <;> rfl

theorem label_B (p b : ℕ) (j : Fin b) (k : Fin 3) :
    label p b (B p b j k) = if k = 0 then none else some j := by
  unfold label B
  rw [orientableBoundaryWord_get_boundary_block]
  fin_cases k <;> rfl

theorem word_pos (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    0 < (orientableBoundaryWord p b).length := by
  rw [orientableBoundaryWord_length]
  omega

def base (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) : Corner p b :=
  ⟨0, word_pos p b hvalid⟩

theorem next_H_step (p b : ℕ) (i j : Fin p) (h : j.val = i.val + 1) :
    next (H p b i 3) = H p b j 0 := by
  apply Fin.ext
  simp only [next, H, orientableHandlePosition_val, orientableBoundaryWord_length]
  rw [Nat.mod_eq_of_lt]
  · omega
  · have hj := j.isLt
    omega

theorem next_H_boundary (p b : ℕ) (i : Fin p) (j : Fin b)
    (hi : i.val + 1 = p) (hj : j.val = 0) :
    next (H p b i 3) = B p b j 0 := by
  apply Fin.ext
  simp only [next, H, B, orientableHandlePosition_val, orientableBoundaryPosition_val,
    orientableBoundaryWord_length]
  rw [Nat.mod_eq_of_lt]
  · omega
  · have hb := j.isLt
    omega

theorem next_H_wrap (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (i : Fin p)
    (hi : i.val + 1 = p) (hb : b = 0) : next (H p b i 3) = base p b hvalid := by
  apply Fin.ext
  simp only [next, H, base, orientableHandlePosition_val, orientableBoundaryWord_length]
  have he : i.val * 4 + 3 + 1 = 4 * p + 3 * b := by omega
  change (_ + 3 + 1) % _ = 0
  rw [he, Nat.mod_self]

theorem next_B_step (p b : ℕ) (i j : Fin b) (h : j.val = i.val + 1) :
    next (B p b i 2) = B p b j 0 := by
  apply Fin.ext
  simp only [next, B, orientableBoundaryPosition_val, orientableBoundaryWord_length]
  rw [Nat.mod_eq_of_lt]
  · omega
  · have hj := j.isLt
    omega

theorem next_B_wrap (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (j : Fin b)
    (hj : j.val + 1 = b) : next (B p b j 2) = base p b hvalid := by
  apply Fin.ext
  simp only [next, B, base, orientableBoundaryPosition_val, orientableBoundaryWord_length]
  have he : 4 * p + j.val * 3 + 2 + 1 = 4 * p + 3 * b := by omega
  change (_ + 2 + 1) % _ = 0
  rw [he, Nat.mod_self]

theorem label_base (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    label p b (base p b hvalid) = none := by
  by_cases hp : 0 < p
  · have he : base p b hvalid = H p b ⟨0, hp⟩ 0 := Fin.ext rfl
    rw [he, label_H]
  · have hb : 0 < b := by omega
    have he : base p b hvalid = B p b ⟨0, hb⟩ 0 := by
      apply Fin.ext
      simp only [base, B, orientableBoundaryPosition_val]
      omega
    rw [he, label_B]
    rfl

theorem label_next_H (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (i : Fin p) :
    label p b (next (H p b i 3)) = none := by
  by_cases hi : i.val + 1 < p
  · rw [next_H_step p b i ⟨i.val + 1, hi⟩ rfl, label_H]
  · have hil : i.val + 1 = p := by have h := i.isLt; omega
    by_cases hb : 0 < b
    · rw [next_H_boundary p b i ⟨0, hb⟩ hil rfl, label_B]
      rfl
    · have hb0 : b = 0 := by omega
      rw [next_H_wrap p b hvalid i hil hb0, label_base]

theorem label_next_B (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (j : Fin b) :
    label p b (next (B p b j 2)) = none := by
  by_cases hj : j.val + 1 < b
  · rw [next_B_step p b j ⟨j.val + 1, hj⟩ rfl, label_B]
    rfl
  · have hjl : j.val + 1 = b := by have h := j.isLt; omega
    rw [next_B_wrap p b hvalid j hjl, label_base]

theorem cornerStep_label (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    {v w : Corner p b} (h : CornerStep p b v w) : label p b v = label p b w := by
  cases h with
  | aStart i => rw [label_H, label_H]
  | aFinish i => rw [label_H, label_H]
  | bStart i => rw [label_H, label_next_H p b hvalid]
  | bFinish i => rw [label_H, label_H]
  | cStart j => rw [label_B, label_next_B p b hvalid]; rfl
  | cFinish j => rw [label_B, label_B]; rfl

theorem cornerEquivalent_label (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    {v w : Corner p b} (h : CornerEquivalent p b v w) : label p b v = label p b w := by
  induction h with
  | rel _ _ hs => exact cornerStep_label p b hvalid hs
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hi hj => exact hi.trans hj

theorem handle_to_start (p b : ℕ) (i : Fin p) (k : Fin 4) :
    CornerEquivalent p b (H p b i k) (H p b i 0) := by
  have ha : CornerEquivalent p b (H p b i 0) (H p b i 3) :=
    Relation.EqvGen.rel _ _ (.aStart i)
  have hf : CornerEquivalent p b (H p b i 1) (H p b i 2) :=
    Relation.EqvGen.rel _ _ (.aFinish i)
  have hb : CornerEquivalent p b (H p b i 2) (H p b i 3) :=
    Relation.EqvGen.rel _ _ (.bFinish i)
  fin_cases k
  · exact Relation.EqvGen.refl _
  · exact hf.trans (hb.trans ha.symm)
  · exact hb.trans ha.symm
  · exact ha.symm

theorem handle_start_to_base (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (i : Fin p) :
    CornerEquivalent p b (H p b i 0) (base p b hvalid) := by
  suffices h : ∀ m : ℕ, ∀ i : Fin p, i.val = m →
      CornerEquivalent p b (H p b i 0) (base p b hvalid) from h i.val i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro i him
      by_cases hm : m = 0
      · have he : H p b i 0 = base p b hvalid := by
          apply Fin.ext
          simp only [H, orientableHandlePosition_val, base]
          omega
        rw [he]
        exact Relation.EqvGen.refl _
      · let j : Fin p := ⟨m - 1, by have hi := i.isLt; omega⟩
        have hj : i.val = j.val + 1 := by simp only [j]; omega
        have hs : CornerEquivalent p b (H p b j 1) (next (H p b j 3)) :=
          Relation.EqvGen.rel _ _ (.bStart j)
        rw [next_H_step p b j i hj] at hs
        exact CornerEquivalent.trans hs.symm ((handle_to_start p b j 1).trans
          (ih j.val (by simp only [j]; omega) j rfl))

theorem handle_to_base (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (i : Fin p) (k : Fin 4) :
    CornerEquivalent p b (H p b i k) (base p b hvalid) :=
  (handle_to_start p b i k).trans (handle_start_to_base p b hvalid i)

theorem boundary_start_to_base (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (j : Fin b) :
    CornerEquivalent p b (B p b j 0) (base p b hvalid) := by
  suffices h : ∀ m : ℕ, ∀ j : Fin b, j.val = m →
      CornerEquivalent p b (B p b j 0) (base p b hvalid) from h j.val j rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro j hjm
      by_cases hm : m = 0
      · have hj0 : j.val = 0 := hjm.trans hm
        by_cases hp : 0 < p
        · let i : Fin p := ⟨p - 1, by omega⟩
          have hi : i.val + 1 = p := by simp only [i]; omega
          have hs : CornerEquivalent p b (H p b i 1) (next (H p b i 3)) :=
            Relation.EqvGen.rel _ _ (.bStart i)
          rw [next_H_boundary p b i j hi hj0] at hs
          exact CornerEquivalent.trans hs.symm (handle_to_base p b hvalid i 1)
        · have he : B p b j 0 = base p b hvalid := by
            apply Fin.ext
            simp only [B, orientableBoundaryPosition_val, base]
            omega
          rw [he]
          exact Relation.EqvGen.refl _
      · let i : Fin b := ⟨m - 1, by have hj := j.isLt; omega⟩
        have hi : j.val = i.val + 1 := by simp only [i]; omega
        have hs : CornerEquivalent p b (B p b i 0) (next (B p b i 2)) :=
          Relation.EqvGen.rel _ _ (.cStart i)
        rw [next_B_step p b i j hi] at hs
        exact CornerEquivalent.trans hs.symm (ih i.val (by simp only [i]; omega) i rfl)

def representative (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) : Option (Fin b) → Corner p b
  | none => base p b hvalid
  | some j => B p b j 1

theorem corner_normal_form (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (v : Corner p b) :
    CornerEquivalent p b v (representative p b hvalid (label p b v)) := by
  rcases corner_decomposition p b v with ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
  · simpa only [label_H, representative] using handle_to_base p b hvalid i k
  · fin_cases k
    · simpa only [label_B, show (⟨0, by decide⟩ : Fin 3) = 0 from rfl,
        ite_true, representative] using
        boundary_start_to_base p b hvalid j
    · rw [label_B]
      change CornerEquivalent p b _ (representative p b hvalid (some j))
      exact Relation.EqvGen.refl _
    · rw [label_B]
      change CornerEquivalent p b _ (representative p b hvalid (some j))
      exact (Relation.EqvGen.rel _ _ (CornerStep.cFinish j)).symm

theorem corner_equiv_iff_label (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v w : Corner p b) : CornerEquivalent p b v w ↔ label p b v = label p b w := by
  constructor
  · exact cornerEquivalent_label p b hvalid
  · intro h
    have hv := corner_normal_form p b hvalid v
    rw [h] at hv
    exact hv.trans (corner_normal_form p b hvalid w).symm

def cornerQuotient (p b : ℕ) := Quot (CornerStep p b)

def quotientLabel (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) : cornerQuotient p b → Option (Fin b) :=
  Quot.lift (label p b) (fun _ _ h => cornerStep_label p b hvalid h)

theorem quotientLabel_bijective (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Function.Bijective (quotientLabel p b hvalid) := by
  constructor
  · intro q r
    induction q using Quot.ind with
    | _ v =>
        induction r using Quot.ind with
        | _ w =>
            intro he
            exact Quot.eqvGen_sound ((corner_equiv_iff_label p b hvalid v w).mpr he)
  · intro x
    cases x with
    | none => exact ⟨Quot.mk _ (base p b hvalid), label_base p b hvalid⟩
    | some j =>
        refine ⟨Quot.mk _ (B p b j 1), ?_⟩
        change label p b (B p b j 1) = some j
        rw [label_B]
        rfl

/-- The generated crossed endpoint relation has one central class and one class per h_j. -/
def cornerQuotientEquiv (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    cornerQuotient p b ≃ Option (Fin b) :=
  Equiv.ofBijective _ (quotientLabel_bijective p b hvalid)

theorem cornerQuotient_card (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Nat.card (cornerQuotient p b) = b + 1 := by
  rw [Nat.card_congr (cornerQuotientEquiv p b hvalid)]
  simp


/-- Read the two crossed endpoint pairs directly from every original library instruction. -/
def ActualCornerStep (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v w : Corner p b) : Prop :=
  ∃ g ∈ (orientableCellComplex p b).polygonalIdentifications
      (orientableCellComplex_occurrencePairingValid hvalid),
    (v = g.source.index ∧ w = next g.target.index) ∨
      (v = next g.source.index ∧ w = g.target.index)

theorem actualCornerStep_equivalent (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    {v w : Corner p b} (h : ActualCornerStep p b hvalid v w) :
    CornerEquivalent p b v w := by
  obtain ⟨g, hg, hvw⟩ := h
  rw [mem_orientable_polygonalIdentifications_iff hvalid] at hg
  rcases hg with ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨j, rfl | rfl⟩
  · change (v = H p b i 0 ∧ w = next (H p b i 2)) ∨
      (v = next (H p b i 0) ∧ w = H p b i 2) at hvw
    rw [show next (H p b i 0) = H p b i 1 from
      next_H_inner p b i (0 : Fin 3)] at hvw
    rw [show next (H p b i 2) = H p b i 3 from
      next_H_inner p b i (2 : Fin 3)] at hvw
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Relation.EqvGen.rel _ _ (CornerStep.aStart i))
    · exact (Relation.EqvGen.rel _ _ (CornerStep.aFinish i))
  · change (v = H p b i 2 ∧ w = next (H p b i 0)) ∨
      (v = next (H p b i 2) ∧ w = H p b i 0) at hvw
    rw [show next (H p b i 0) = H p b i 1 from
      next_H_inner p b i (0 : Fin 3)] at hvw
    rw [show next (H p b i 2) = H p b i 3 from
      next_H_inner p b i (2 : Fin 3)] at hvw
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Relation.EqvGen.rel _ _ (CornerStep.aFinish i)).symm
    · exact (Relation.EqvGen.rel _ _ (CornerStep.aStart i)).symm
  · change (v = H p b i 1 ∧ w = next (H p b i 3)) ∨
      (v = next (H p b i 1) ∧ w = H p b i 3) at hvw
    rw [show next (H p b i 1) = H p b i 2 from
      next_H_inner p b i (1 : Fin 3)] at hvw
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Relation.EqvGen.rel _ _ (CornerStep.bStart i))
    · exact (Relation.EqvGen.rel _ _ (CornerStep.bFinish i))
  · change (v = H p b i 3 ∧ w = next (H p b i 1)) ∨
      (v = next (H p b i 3) ∧ w = H p b i 1) at hvw
    rw [show next (H p b i 1) = H p b i 2 from
      next_H_inner p b i (1 : Fin 3)] at hvw
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Relation.EqvGen.rel _ _ (CornerStep.bFinish i)).symm
    · exact (Relation.EqvGen.rel _ _ (CornerStep.bStart i)).symm
  · change (v = B p b j 0 ∧ w = next (B p b j 2)) ∨
      (v = next (B p b j 0) ∧ w = B p b j 2) at hvw
    rw [show next (B p b j 0) = B p b j 1 from
      next_B_inner p b j (0 : Fin 2)] at hvw
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Relation.EqvGen.rel _ _ (CornerStep.cStart j))
    · exact (Relation.EqvGen.rel _ _ (CornerStep.cFinish j))
  · change (v = B p b j 2 ∧ w = next (B p b j 0)) ∨
      (v = next (B p b j 2) ∧ w = B p b j 0) at hvw
    rw [show next (B p b j 0) = B p b j 1 from
      next_B_inner p b j (0 : Fin 2)] at hvw
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Relation.EqvGen.rel _ _ (CornerStep.cFinish j)).symm
    · exact (Relation.EqvGen.rel _ _ (CornerStep.cStart j)).symm

theorem cornerStep_actual (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    {v w : Corner p b} (h : CornerStep p b v w) :
    ActualCornerStep p b hvalid v w := by
  cases h with
  | aStart i =>
      refine ⟨orientableHandleAIdentification i, orientableHandleAIdentification_mem hvalid i, ?_⟩
      left
      exact ⟨rfl, (next_H_inner p b i (2 : Fin 3)).symm⟩
  | aFinish i =>
      refine ⟨orientableHandleAIdentification i, orientableHandleAIdentification_mem hvalid i, ?_⟩
      right
      change H p b i 1 = next (H p b i 0) ∧ _ = _
      exact ⟨(next_H_inner p b i (0 : Fin 3)).symm, rfl⟩
  | bStart i =>
      refine ⟨orientableHandleBIdentification i, orientableHandleBIdentification_mem hvalid i, ?_⟩
      exact Or.inl ⟨rfl, rfl⟩
  | bFinish i =>
      refine ⟨orientableHandleBIdentification i, orientableHandleBIdentification_mem hvalid i, ?_⟩
      right
      change H p b i 2 = next (H p b i 1) ∧ _ = _
      exact ⟨(next_H_inner p b i (1 : Fin 3)).symm, rfl⟩
  | cStart j =>
      refine ⟨orientableBoundaryIdentification j, orientableBoundaryIdentification_mem hvalid j, ?_⟩
      exact Or.inl ⟨rfl, rfl⟩
  | cFinish j =>
      refine ⟨orientableBoundaryIdentification j, orientableBoundaryIdentification_mem hvalid j, ?_⟩
      right
      change B p b j 1 = next (B p b j 0) ∧ _ = _
      exact ⟨(next_B_inner p b j (0 : Fin 2)).symm, rfl⟩

/-- No placeholder vertex type is used: this is the EqvGen of the original side instructions. -/
theorem actualCornerEquivalent_iff (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (v w : Corner p b) :
    Relation.EqvGen (ActualCornerStep p b hvalid) v w ↔ CornerEquivalent p b v w := by
  constructor
  · intro h
    induction h with
    | rel _ _ hs => exact actualCornerStep_equivalent p b hvalid hs
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hi hj => exact CornerEquivalent.trans hi hj
  · exact Relation.EqvGen.mono (fun _ _ h => cornerStep_actual p b hvalid h) v w

/-- Actual corner classes, computed from the original polygonalIdentifications. -/
def actualCornerQuotientEquiv (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Quot (ActualCornerStep p b hvalid) ≃ Option (Fin b) :=
  Equiv.ofBijective (Quot.lift (label p b) (fun _ _ h =>
    cornerEquivalent_label p b hvalid (actualCornerStep_equivalent p b hvalid h))) (by
      constructor
      · intro x y
        induction x using Quot.ind with
        | _ v =>
          induction y using Quot.ind with
          | _ w =>
            intro he
            exact Quot.eqvGen_sound ((actualCornerEquivalent_iff p b hvalid v w).mpr
              ((corner_equiv_iff_label p b hvalid v w).mpr he))
      · intro q
        cases q with
        | none => exact ⟨Quot.mk _ (base p b hvalid), label_base p b hvalid⟩
        | some j =>
          refine ⟨Quot.mk _ (B p b j 1), ?_⟩
          change label p b (B p b j 1) = some j
          rw [label_B]
          rfl)

end WP.Topology.CanonicalOrientableBoundary
