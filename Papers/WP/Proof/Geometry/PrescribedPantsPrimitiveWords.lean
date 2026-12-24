import Papers.WP.Proof.Geometry.ActualPantsMarkedReflectionDeck
import Mathlib.Algebra.Group.Int.TypeTags

/-! The three geometric boundary words are primitive and distinct as
unoriented conjugacy classes. -/

noncomputable section

namespace WP.V5.Local.BorderedSource

private def reflectionWordExponent (a : Bool) : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift (fun b => if a = b then Multiplicative.ofAdd 1 else 1)

private theorem reflectionWordExponent_false (a : Bool) :
    reflectionWordExponent a (FreeGroup.of false) =
      if a = false then Multiplicative.ofAdd 1 else 1 :=
  FreeGroup.lift_apply_of

private theorem reflectionWordExponent_true (a : Bool) :
    reflectionWordExponent a (FreeGroup.of true) =
      if a = true then Multiplicative.ofAdd 1 else 1 :=
  FreeGroup.lift_apply_of

private theorem reflectionWordExponent_minus_one (i : Fin 3) :
    ∃ b : Bool, (reflectionWordExponent b (prescribedPantsEndWords i)).toAdd = -1 := by
  fin_cases i
  · refine ⟨false, ?_⟩
    change (reflectionWordExponent false ((FreeGroup.of false)⁻¹)).toAdd = -1
    simp [map_inv, reflectionWordExponent_false]
  · refine ⟨true, ?_⟩
    change (reflectionWordExponent true ((FreeGroup.of true)⁻¹)).toAdd = -1
    simp [map_inv, reflectionWordExponent_true]
  · refine ⟨false, ?_⟩
    change (reflectionWordExponent false
      (FreeGroup.of true * (FreeGroup.of false)⁻¹)).toAdd = -1
    simp [map_mul, map_inv, reflectionWordExponent_true, reflectionWordExponent_false]

/-- Each literal marked reflection boundary word is not a proper positive
power, hence its actual deck realization is primitive. -/
theorem prescribedPantsEndWords_no_proper_power (i : Fin 3) (g : FreeGroup Bool)
    (m : ℕ) (hm : 2 ≤ m) : g ^ m ≠ prescribedPantsEndWords i := by
  obtain ⟨b, hb⟩ := reflectionWordExponent_minus_one i
  intro he
  have hE := congrArg (fun w => (reflectionWordExponent b w).toAdd) he
  change (reflectionWordExponent b (g ^ m)).toAdd =
    (reflectionWordExponent b (prescribedPantsEndWords i)).toAdd at hE
  rw [map_pow, Int.toAdd_pow, hb] at hE
  have h := congrArg Int.natAbs hE
  rw [Int.natAbs_mul, Int.natAbs_natCast, show Int.natAbs (-1 : ℤ) = 1 by decide, mul_comm] at h
  exact (by omega : m ≠ 1) (Nat.dvd_one.mp ⟨_, h.symm⟩)

private theorem reflectionWordExponent_vanish_plan (i : Fin 3) (b : Bool) :
    reflectionWordExponent b (prescribedPantsEndWords i) = 1 ↔
      (i = 0 ∧ b = true) ∨ (i = 1 ∧ b = false) := by
  fin_cases i
  · change reflectionWordExponent b ((FreeGroup.of false)⁻¹) = 1 ↔ _
    cases b <;> simp [map_inv, reflectionWordExponent_false]
  · change reflectionWordExponent b ((FreeGroup.of true)⁻¹) = 1 ↔ _
    cases b <;> simp [map_inv, reflectionWordExponent_true]
  · change reflectionWordExponent b (FreeGroup.of true * (FreeGroup.of false)⁻¹) = 1 ↔ _
    cases b <;> simp [map_mul, map_inv, reflectionWordExponent_true, reflectionWordExponent_false]

/-- Different marked reflection ends cannot be conjugate, even after
reversing the orientation of one circuit. -/
theorem prescribedPantsEndWords_distinct_unoriented (i j : Fin 3) (hij : i ≠ j)
    (g : FreeGroup Bool) :
    ¬ (g * prescribedPantsEndWords i * g⁻¹ = prescribedPantsEndWords j ∨
      g * (prescribedPantsEndWords i)⁻¹ * g⁻¹ = prescribedPantsEndWords j) := by
  intro h
  have hV (b : Bool) : reflectionWordExponent b (prescribedPantsEndWords i) = 1 ↔
      reflectionWordExponent b (prescribedPantsEndWords j) = 1 := by
    rcases h with h | h
    · have h' := congrArg (reflectionWordExponent b) h
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul] at h'
      rw [h']
    · have h' := congrArg (reflectionWordExponent b) h
      rw [map_mul, map_mul, map_inv, map_inv, mul_right_comm, mul_inv_cancel, one_mul] at h'
      rw [← h', inv_eq_one]
  have h0 : i = 0 ↔ j = 0 := by
    simpa [reflectionWordExponent_vanish_plan] using hV true
  have h1 : i = 1 ↔ j = 1 := by
    simpa [reflectionWordExponent_vanish_plan] using hV false
  exact hij (by fin_cases i <;> fin_cases j <;> simp_all)

end WP.V5.Local.BorderedSource
