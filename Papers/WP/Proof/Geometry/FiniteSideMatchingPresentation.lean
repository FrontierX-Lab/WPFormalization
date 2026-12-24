import Vendor.SurfaceClassification.FiniteCyclicCanonical

/-!
A finite side involution determines a genuine one-face signed boundary word. Fixed sides are
unpaired; a two-element orbit is read once in each orientation. No classification result is
included in the input data.
-/

noncomputable section

namespace WP.Topology.PartialMatchingClassification

open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex

/-- Finite side labels with an involutive matching; fixed labels remain physical sides. -/
structure FiniteSideMatching (n : ℕ) where
  mate : Equiv.Perm (Fin n)
  involutive : Function.Involutive mate

namespace FiniteSideMatching

variable {n : ℕ} (M : FiniteSideMatching n)

/-- Each edge is named by the smaller of its one or two boundary occurrences. -/
abbrev Edge := {i : Fin n // i ≤ M.mate i}

local instance : BEq M.Edge := instBEqOfDecidableEq

/-- The unoriented edge carried by an original side occurrence. -/
def edge (i : Fin n) : M.Edge :=
  ⟨min i (M.mate i), by
    by_cases hi : i ≤ M.mate i
    · rw [min_eq_left hi]
      exact hi
    · rw [min_eq_right (le_of_not_ge hi), M.involutive i]
      exact le_of_not_ge hi⟩

@[simp]
theorem edge_mate (i : Fin n) : M.edge (M.mate i) = M.edge i := by
  apply Subtype.ext
  change min (M.mate i) (M.mate (M.mate i)) = min i (M.mate i)
  rw [M.involutive i, min_comm]

@[simp]
theorem edge_representative (e : M.Edge) : M.edge e.val = e := by
  apply Subtype.ext
  exact min_eq_left e.property

theorem edge_eq_edge_iff (i j : Fin n) :
    M.edge i = M.edge j ↔ i = j ∨ i = M.mate j := by
  constructor
  · intro he
    have hv := congrArg Subtype.val he
    change min i (M.mate i) = min j (M.mate j) at hv
    by_cases hi : i ≤ M.mate i <;> by_cases hj : j ≤ M.mate j
    · exact Or.inl (by simpa only [min_eq_left hi, min_eq_left hj] using hv)
    · exact Or.inr (by simpa only [min_eq_left hi, min_eq_right (le_of_not_ge hj)] using hv)
    · apply Or.inr
      have h : M.mate i = j := by
        simpa only [min_eq_right (le_of_not_ge hi), min_eq_left hj] using hv
      simpa only [M.involutive i] using congrArg M.mate h
    · apply Or.inl
      apply M.mate.injective
      simpa only [min_eq_right (le_of_not_ge hi), min_eq_right (le_of_not_ge hj)] using hv
  · rintro (rfl | rfl)
    · rfl
    · exact M.edge_mate j

theorem edge_fiber (e : M.Edge) (i : Fin n) :
    M.edge i = e ↔ i = e.val ∨ i = M.mate e.val := by
  simpa only [edge_representative] using M.edge_eq_edge_iff i e.val

/-- The lower occurrence is positive; its distinct mate is negative. -/
def dart (i : Fin n) : SignedDart M.Edge :=
  if i ≤ M.mate i then .pos (M.edge i) else .neg (M.edge i)

@[simp]
theorem edgeOfDart_dart (i : Fin n) :
    FiniteCyclicPresentation.edgeOfDart (M.dart i) = M.edge i := by
  unfold dart
  split <;> rfl

theorem dart_mate (i : Fin n) (hi : M.mate i ≠ i) :
    M.dart (M.mate i) = SignedDart.flip (M.dart i) := by
  by_cases h : i ≤ M.mate i
  · have ht : ¬M.mate i ≤ M.mate (M.mate i) := by
      rw [M.involutive i]
      exact not_le.mpr (lt_of_le_of_ne h (Ne.symm hi))
    simp only [dart, ite_eq_left h, ite_eq_right ht, edge_mate, SignedDart.flip]
  · have ht : M.mate i ≤ M.mate (M.mate i) := by
      rw [M.involutive i]
      exact le_of_not_ge h
    simp only [dart, ite_eq_right h, ite_eq_left ht, edge_mate, SignedDart.flip]

theorem flip_ne (d : SignedDart M.Edge) : SignedDart.flip d ≠ d := by
  cases d <;> simp only [SignedDart.flip, ne_eq, reduceCtorEq, not_false_eq_true]

theorem dart_injective : Function.Injective M.dart := by
  intro i j hij
  have he := congrArg FiniteCyclicPresentation.edgeOfDart hij
  simp only [edgeOfDart_dart] at he
  rcases (M.edge_eq_edge_iff i j).mp he with h | h
  · exact h
  · by_cases hj : M.mate j = j
    · exact h.trans hj
    · have hd := M.dart_mate j hj
      rw [← h, hij] at hd
      exact False.elim (M.flip_ne (M.dart j) hd.symm)

theorem dart_eq_flip_iff (i j : Fin n) :
    M.dart j = SignedDart.flip (M.dart i) ↔ j = M.mate i ∧ M.mate i ≠ i := by
  constructor
  · intro h
    have he := congrArg FiniteCyclicPresentation.edgeOfDart h
    simp only [edgeOfDart_dart, FiniteCyclicPresentation.edgeOfDart_flip] at he
    have hne : j ≠ i := by
      intro heq
      subst j
      exact M.flip_ne (M.dart i) h.symm
    rcases (M.edge_eq_edge_iff j i).mp he with heq | heq
    · exact False.elim (hne heq)
    · exact ⟨heq, fun hf => hne (heq.trans hf)⟩
  · rintro ⟨rfl, hi⟩
    exact M.dart_mate i hi

/-- The word preserves the original cyclic order of every side occurrence. -/
def word : List (SignedDart M.Edge) := List.ofFn M.dart

@[simp]
theorem word_length : M.word.length = n := by
  simp only [word, List.length_ofFn]

theorem word_ne_nil (hn : 0 < n) : M.word ≠ [] := by
  intro h
  have he := congrArg List.length h
  rw [word_length] at he
  simp only [List.length_nil] at he
  omega

theorem word_edge_count (e : M.Edge) :
    (M.word.map FiniteCyclicPresentation.edgeOfDart).count e =
      (Finset.univ.filter (fun i : Fin n => M.edge i = e)).card := by
  have hm : M.word.map FiniteCyclicPresentation.edgeOfDart = List.ofFn M.edge := by
    simp only [word, List.map_ofFn, Function.comp_def, edgeOfDart_dart]
  rw [hm]
  simpa only [List.Vector.get_ofFn, List.Vector.toList_ofFn] using
    (Fin.card_filter_univ_eq_vector_get_eq_count e (List.Vector.ofFn M.edge)).symm

theorem edge_count_one_or_two (e : M.Edge) :
    (M.word.map FiniteCyclicPresentation.edgeOfDart).count e = 1 ∨
      (M.word.map FiniteCyclicPresentation.edgeOfDart).count e = 2 := by
  rw [M.word_edge_count]
  have hs : Finset.univ.filter (fun i : Fin n => M.edge i = e) =
      {e.val, M.mate e.val} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, M.edge_fiber,
      Finset.mem_insert, Finset.mem_singleton]
  rw [hs]
  exact Finset.card_pair_eq_one_or_two

/-- The existing library adapter enumerates the constructed edge names exactly once. -/
def presentation : FiniteCyclicPresentation :=
  FiniteCyclicPresentation.ofOneFaceWord M.word

theorem presentation_valid (hn : 0 < n) : M.presentation.IsSurfaceValid :=
  FiniteCyclicPresentation.ofOneFaceWord_isSurfaceValid M.word
    (M.word_ne_nil hn) M.edge_count_one_or_two

theorem presentation_connected : M.presentation.IsConnected :=
  FiniteCyclicPresentation.ofOneFaceWord_isConnected M.word

/-- The same word also supplies the typed one-face polygon used by the realization bridge. -/
theorem typed_presentation_valid (hn : 0 < n) :
    (oneFacePresentation M.Edge M.word).OccurrencePairingValid := by
  apply oneFacePresentation_occurrencePairingValid M.word (M.word_ne_nil hn)
  intro e
  rw [wordEdgeOccurrences_card_eq_count_edgeName,
    ← FiniteCyclicPresentation.map_edgeOfDart_eq_map_edgeName]
  exact M.edge_count_one_or_two e

end FiniteSideMatching

end WP.Topology.PartialMatchingClassification
