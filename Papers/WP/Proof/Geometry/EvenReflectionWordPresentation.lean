module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Algebra.Ring.Parity

/-! A free marked even subgroup from a genuine reduced-word reflection action. -/

@[expose] public section

namespace WP.Geometry.HyperbolicModel.ConvexDomain

variable {α G : Type*} [Group G]

private def reflectionWord (M : Option α → G) (w : List (Option α)) : G := (w.map M).prod

private def letter : Option α → FreeGroup α
  | none => 1
  | some a => FreeGroup.of a

private def readAlternating : Bool → List (Option α) → FreeGroup α
  | _, [] => 1
  | sign, a :: w => (if sign then letter a else (letter a)⁻¹) * readAlternating (!sign) w

private theorem reflectionWord_reduce (M : Option α → G)
    (hSquare : ∀ a, M a * M a = 1) (w : List (Option α)) :
    ∃ v : List (Option α), v.IsChain (· ≠ ·) ∧ reflectionWord M v = reflectionWord M w ∧
      ∀ sign, readAlternating sign v = readAlternating sign w := by
  classical
  induction w with
  | nil => exact ⟨[], by simp⟩
  | cons a w ih =>
      obtain ⟨v, hChain, hEval, hRead⟩ := ih
      cases v with
      | nil =>
          refine ⟨[a], by simp, ?_, fun sign => ?_⟩
          · change M a * reflectionWord M [] = M a * reflectionWord M w
            rw [hEval]
          · simp only [readAlternating]
            rw [← hRead (!sign)]
            rfl
      | cons b v =>
          by_cases he : a = b
          · subst b
            refine ⟨v, hChain.tail, ?_, fun sign => ?_⟩
            · change reflectionWord M v = M a * reflectionWord M w
              rw [← hEval]
              change reflectionWord M v = M a * (M a * reflectionWord M v)
              rw [← mul_assoc, hSquare, one_mul]
            · rw [readAlternating, ← hRead (!sign)]
              cases sign <;> simp [readAlternating]
          · refine ⟨a :: b :: v, List.isChain_cons_cons.mpr ⟨he, hChain⟩, ?_, fun sign => ?_⟩
            · change M a * reflectionWord M (b :: v) = M a * reflectionWord M w
              rw [hEval]
            · simp only [readAlternating]
              change _ * readAlternating (!sign) (b :: v) = _ * readAlternating (!sign) w
              rw [hRead]

private def signedMirrorWord : List (α × Bool) → List (Option α)
  | [] => []
  | (a, true) :: w => some a :: none :: signedMirrorWord w
  | (a, false) :: w => none :: some a :: signedMirrorWord w

private theorem reflectionWord_signed (M : Option α → G) (hSquare : ∀ a, M a * M a = 1)
    (w : List (α × Bool)) :
    reflectionWord M (signedMirrorWord w) =
      FreeGroup.lift (fun a => M (some a) * M none) (FreeGroup.mk w) := by
  rw [FreeGroup.lift_mk]
  have hInv (a : Option α) : (M a)⁻¹ = M a :=
    inv_eq_of_mul_eq_one_right (hSquare a)
  induction w with
  | nil => simp [signedMirrorWord, reflectionWord]
  | cons e w ih =>
      obtain ⟨a, s⟩ := e
      cases s
      · simpa [signedMirrorWord, reflectionWord, mul_assoc, hInv] using
          congrArg (fun t => (M none * M (some a)) * t) ih
      · simpa [signedMirrorWord, reflectionWord, mul_assoc] using
          congrArg (fun t => (M (some a) * M none) * t) ih

private theorem readAlternating_signed (w : List (α × Bool)) :
    readAlternating true (signedMirrorWord w) = FreeGroup.mk w := by
  rw [← FreeGroup.lift_of_apply (FreeGroup.mk w), FreeGroup.lift_mk]
  induction w with
  | nil => simp [readAlternating, signedMirrorWord]
  | cons e w ih =>
      obtain ⟨a, s⟩ := e
      cases s
      · simpa [readAlternating, signedMirrorWord, letter] using
          congrArg (fun t => (FreeGroup.of a)⁻¹ * t) ih
      · simpa [readAlternating, signedMirrorWord, letter] using
          congrArg (fun t => FreeGroup.of a * t) ih

/-- Actual reflecting involutions give a freely marked even subgroup when
every nonempty reduced word acts nontrivially. The marking is the product of
each listed reflection with the distinguished one. -/
theorem reflectionEvenLift_injective (M : Option α → G)
    (hSquare : ∀ a, M a * M a = 1)
    (hReduced : ∀ a w, (a :: w).IsChain (· ≠ ·) → ((a :: w).map M).prod ≠ 1) :
    Function.Injective (FreeGroup.lift (fun a => M (some a) * M none)) := by
  classical
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  obtain ⟨v, hV, hEval, hRead⟩ := reflectionWord_reduce M hSquare (signedMirrorWord g.toWord)
  have he : reflectionWord M v = 1 := by
    rw [hEval, reflectionWord_signed _ hSquare, FreeGroup.mk_toWord]
    exact hg
  have hn : v = [] := by
    cases v with
    | nil => rfl
    | cons a w => exact (hReduced a w hV he).elim
  simpa [hn, readAlternating, readAlternating_signed, FreeGroup.mk_toWord] using (hRead true).symm

/-- Each actual even product comes from the marked pair generators. -/
theorem reflectionEvenLift_contains_even_word (M : Option α → G)
    (hSquare : ∀ a, M a * M a = 1) (w : List (Option α)) (hW : Even w.length) :
    ∃ g : FreeGroup α, FreeGroup.lift (fun a => M (some a) * M none) g = (w.map M).prod := by
  let f := FreeGroup.lift (fun a => M (some a) * M none)
  have hLetter (a : Option α) : f (letter a) = M a * M none := by
    cases a with
    | none => exact (map_one f).trans (hSquare none).symm
    | some a => exact FreeGroup.lift_apply_of
  have hInv (a : Option α) : (M a)⁻¹ = M a := inv_eq_of_mul_eq_one_right (hSquare a)
  refine ⟨readAlternating true w, ?_⟩
  change f (readAlternating true w) = reflectionWord M w
  induction w using List.twoStepInduction with
  | nil => exact map_one f
  | singleton a => simp at hW
  | cons_cons a b w ih _ =>
      have hTail : Even w.length := by
        rw [even_iff_two_dvd] at hW ⊢
        simp only [List.length_cons] at hW
        omega
      have ih' := ih hTail
      change f (letter a * ((letter b)⁻¹ * readAlternating true w)) =
        M a * (M b * reflectionWord M w)
      rw [map_mul, map_mul, map_inv, hLetter, hLetter, ih', mul_inv_rev, hInv, hInv]
      calc
        _ = M a * ((M none * M none) * (M b * reflectionWord M w)) := by
          simp only [mul_assoc]
        _ = _ := by rw [hSquare, one_mul]

end WP.Geometry.HyperbolicModel.ConvexDomain
