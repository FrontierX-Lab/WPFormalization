import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingExtraction

/-! Factorization of the sampler at a labelled boundary or a partition of the boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

theorem extract_erase (d : List ℕ) (j : ℕ) (hj : j < d.length)
    (f : ℝ → ℝ) (b : List ℝ → ℝ) :
    extract d (fun L => f L[j]! * b (L.eraseIdx j)) =
      pick d[j]! f * extract (d.eraseIdx j) b := by
  induction d generalizing j b with
  | nil => simp at hj
  | cons k d ih =>
    rw [extract_cons]
    cases j with
    | zero =>
      simp only [List.getElem!_cons_zero, List.eraseIdx_zero, List.tail_cons,
        pick_factor, extract_const]
    | succ j =>
      simp only [List.getElem!_cons_succ, List.eraseIdx_cons_succ, pick_const, extract_cons]
      exact ih j (Nat.lt_of_succ_lt_succ hj) (fun L => pick k fun x => b (x :: L))

def choose {α : Type} [Inhabited α] (p : ℕ → Bool) (L : List α) :=
  ((List.range L.length).filter p).map fun j => L[j]!

theorem choose_cons {α : Type} [Inhabited α] (p : ℕ → Bool) (x : α) (L : List α) :
    choose p (x :: L) =
      if p 0 then x :: choose (p ∘ Nat.succ) L else choose (p ∘ Nat.succ) L := by
  cases e : p 0 <;> simp [choose, List.range_succ_eq_map, List.filter_map, e, Function.comp_def]

theorem extract_partition (d : List ℕ) (p : ℕ → Bool) (f b : List ℝ → ℝ) :
    extract d (fun L => f (choose p L) * b (choose (fun i => !p i) L)) =
      extract (choose p d) f * extract (choose (fun i => !p i) d) b := by
  induction d generalizing p f b with
  | nil => rfl
  | cons k d ih =>
    rw [extract_cons]
    cases e : p 0
    · simp only [choose_cons, e, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        pick_const, extract_cons]
      exact ih (p ∘ Nat.succ) f (fun L => pick k fun x => b (x :: L))
    · simp only [choose_cons, e, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        pick_factor, extract_cons]
      exact ih (p ∘ Nat.succ) (fun L => pick k fun x => f (x :: L)) b

theorem choose_map (d : List ℕ) (p : ℕ → Bool) :
    (choose p d).map Int.ofNat = choose p (d.map Int.ofNat) := by
  induction d generalizing p with
  | nil => rfl
  | cons k d ih => cases e : p 0 <;> simp [choose_cons, e, ih]

theorem choose_selected (d : List ℕ) (I : Finset ℕ) :
    (choose (fun i => decide (i ∈ I)) d).map Int.ofNat =
      WP.selected (d.map Int.ofNat) I := choose_map _ _

theorem choose_complement (d : List ℕ) (I : Finset ℕ) :
    (choose (fun i => !decide (i ∈ I)) d).map Int.ofNat =
      WP.selected (d.map Int.ofNat) (Finset.range d.length \ I) := by
  rw [choose_map]
  unfold choose WP.selected
  congr 1
  refine List.filter_congr fun i hi => ?_
  have hh := List.mem_range.mp hi
  rw [List.length_map] at hh
  simp [hh]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
