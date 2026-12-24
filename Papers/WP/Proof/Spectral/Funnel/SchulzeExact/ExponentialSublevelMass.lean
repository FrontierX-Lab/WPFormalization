import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute exponential mass from an exact exponential count of the
physical sublevels. -/

noncomputable section
set_option autoImplicit false

open Real Set

namespace WP.V5.Spectral.SchulzeExact

/-- A nonnegative length with at most exponential level growth yields
absolute summability at every strictly larger decay exponent. -/
theorem exponential_mass_of_sublevel_count {I : Type*} (L : I → ℝ)
    (hPos : ∀ i, 0 ≤ L i) (C a : ℝ) (ha : 1 < a)
    (hCount : ∀ r : ℝ, 0 < r →
      Set.Finite {i | L i ≤ r} ∧ (Nat.card {i // L i ≤ r} : ℝ) ≤ C * exp r) :
    Summable (fun i => exp (-a * L i)) ∧
      (∑' i, exp (-a * L i)) ≤ C * exp 1 / (1 - exp (1 - a)) := by
  classical
  let bin (i : I) := ⌊L i⌋₊
  let q := exp (1 - a)
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have hQ := summable_geometric_of_lt_one hq0 hq1
  have hA (A : Finset I) :
      (∑ i ∈ A, exp (-a * L i)) ≤ C * exp 1 / (1 - exp (1 - a)) := by
    have hB (n : ℕ) :
        (∑ i ∈ A.filter (fun i => bin i = n), exp (-a * L i)) ≤
          (C * exp 1) * q ^ n := by
      let B := A.filter (fun i => bin i = n)
      let D : Set I := {i | L i ≤ (n : ℝ) + 1}
      have hD : Set.Finite D ∧ (Nat.card D : ℝ) ≤ C * exp ((n : ℝ) + 1) :=
        hCount _ (by positivity)
      have hSub : (↑B : Set I) ⊆ D := by
        intro i hi
        have he := (Finset.mem_filter.mp hi).2
        have hi' := Nat.lt_floor_add_one (L i)
        change (bin i : ℝ) + 1 > L i at hi'
        rw [he] at hi'
        exact hi'.le
      have hCard : (B.card : ℝ) ≤ (Nat.card D : ℝ) := by
        have h := Set.ncard_le_ncard hSub hD.1
        change (↑B : Set I).ncard ≤ D.ncard at h
        rw [Set.ncard_coe_finset] at h
        exact_mod_cast h
      calc
        _ ≤ ∑ _i ∈ B, exp (-a * (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro i hi
          have he := (Finset.mem_filter.mp hi).2
          have hl := Nat.floor_le (hPos i)
          change (bin i : ℝ) ≤ L i at hl
          rw [he] at hl
          exact exp_le_exp.mpr (by nlinarith)
        _ = (B.card : ℝ) * exp (-a * (n : ℝ)) := by simp
        _ ≤ C * exp ((n : ℝ) + 1) * exp (-a * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (hCard.trans hD.2) (exp_pos _).le
        _ = (C * exp 1) * q ^ n := by
          dsimp only [q]
          rw [← exp_nat_mul, mul_assoc, ← exp_add]
          rw [mul_assoc, ← exp_add]
          congr 1
          congr 1
          ring
    have hCn : 0 ≤ C := by
      have h := (hCount 1 zero_lt_one).2
      exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h) (exp_pos _)
    calc
      _ = ∑ n ∈ A.image bin, ∑ i ∈ A.filter (fun i => bin i = n), exp (-a * L i) :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem bin hi) _).symm
      _ ≤ ∑ n ∈ A.image bin, (C * exp 1) * q ^ n := Finset.sum_le_sum (fun n _ => hB n)
      _ ≤ ∑' n : ℕ, (C * exp 1) * q ^ n := (hQ.mul_left _).sum_le_tsum _ (fun _ _ => by positivity)
      _ = _ := by
        rw [hQ.tsum_mul_left,tsum_geometric_of_lt_one hq0 hq1]
        dsimp only [q]
        ring
  have hNonneg (i : I) : 0 ≤ exp (-a * L i) := (exp_pos _).le
  exact ⟨summable_of_sum_le hNonneg hA, Real.tsum_le_of_sum_le hNonneg hA⟩

end WP.V5.Spectral.SchulzeExact
