import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.Ring

/-! Constant and variable parts of a two-variable formal power series. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Finsupp IsLocalRing MvPowerSeries

namespace WP.AlgebraicGeometry

variable {R : Type*} [CommRing R]

/-- A two-variable power series is the sum of its constant term and its two variable parts. -/
theorem binaryPowerSeries_eq_constant_add_variables (p : MvPowerSeries (Fin 2) R) :
    ∃ a b : MvPowerSeries (Fin 2) R,
      p = MvPowerSeries.C (constantCoeff p) + MvPowerSeries.X 0 * a + MvPowerSeries.X 1 * b := by
  classical
  let d₀ : Fin 2 →₀ ℕ := single 0 1
  let d₁ : Fin 2 →₀ ℕ := single 1 1
  let a : MvPowerSeries (Fin 2) R := fun d => coeff (d + d₀) p
  let b : MvPowerSeries (Fin 2) R := fun d => if d 0 = 0 then coeff (d + d₁) p else 0
  have h₀ (d : Fin 2 →₀ ℕ) : coeff d (MvPowerSeries.X 0 * a) = if d 0 = 0 then 0 else coeff d p := by
    change coeff d (monomial d₀ 1 * a) = _
    rw [coeff_monomial_mul]
    by_cases h : d 0 = 0
    · rw [ite_eq_left h, ite_eq_right (by
        change ¬ single (0 : Fin 2) 1 ≤ d
        rw [single_le_iff, h]
        decide)]
    · have hd : d₀ ≤ d := single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
      rw [ite_eq_right h, ite_eq_left hd, one_mul]
      change coeff ((d - d₀) + d₀) p = _
      rw [tsub_add_cancel_of_le hd]
  have h₁ (d : Fin 2 →₀ ℕ) : coeff d (MvPowerSeries.X 1 * b) =
      if d 1 = 0 then 0 else if d 0 = 0 then coeff d p else 0 := by
    change coeff d (monomial d₁ 1 * b) = _
    rw [coeff_monomial_mul]
    by_cases h : d 1 = 0
    · rw [ite_eq_left h, ite_eq_right (by
        change ¬ single (1 : Fin 2) 1 ≤ d
        rw [single_le_iff, h]
        decide)]
    · have hd : d₁ ≤ d := single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
      rw [ite_eq_right h, ite_eq_left hd, one_mul]
      change (if (d - d₁) 0 = 0 then coeff ((d - d₁) + d₁) p else 0) = _
      rw [tsub_add_cancel_of_le hd]
      simp [d₁, Finsupp.tsub_apply]
  refine ⟨a, b, ?_⟩
  ext d
  rw [map_add, map_add, h₀, h₁]
  by_cases hd : d = 0
  · subst d
    simp [coeff_zero_eq_constantCoeff_apply]
  · rw [coeff_C_of_ne_zero hd]
    by_cases h : d 0 = 0
    · have h' : d 1 ≠ 0 := by
        intro h'
        apply hd
        ext i
        fin_cases i <;> assumption
      simp [h, h']
    · simp [h]

/-- A power series in the maximal ideal is a constant from the base maximal ideal plus its two variable parts. -/
theorem binaryPowerSeries_maximal_decomposition [IsLocalRing R] (p : MvPowerSeries (Fin 2) R)
    (hp : p ∈ maximalIdeal (MvPowerSeries (Fin 2) R)) :
    ∃ c ∈ maximalIdeal R, ∃ a b : MvPowerSeries (Fin 2) R,
      p = MvPowerSeries.C c + MvPowerSeries.X 0 * a + MvPowerSeries.X 1 * b := by
  have hc : constantCoeff p ∈ maximalIdeal R := by
    change ¬ IsUnit (constantCoeff p)
    exact fun h => hp (MvPowerSeries.isUnit_iff_constantCoeff.mpr h)
  obtain ⟨a, b, h⟩ := binaryPowerSeries_eq_constant_add_variables p
  exact ⟨constantCoeff p, hc, a, b, h⟩

/-- An adically separated target determines a map from binary power series by its constants and the two topologically nilpotent variable images. -/
theorem binaryPowerSeries_hom_ext_of_adic {S : Type*} [CommRing S]
    (I : Ideal S) [IsHausdorff I S] (f g : MvPowerSeries (Fin 2) R →+* S)
    (hC : ∀ a, f (MvPowerSeries.C a) = g (MvPowerSeries.C a))
    (hX : ∀ i, f (MvPowerSeries.X i) = g (MvPowerSeries.X i))
    (hfX : ∀ i, f (MvPowerSeries.X i) ∈ I) : f = g := by
  have hdifference (n : ℕ) : ∀ p, f p - g p ∈ I ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro p
      obtain ⟨a, b, hp⟩ := binaryPowerSeries_eq_constant_add_variables p
      have hsum : f p - g p = f (MvPowerSeries.X 0) * (f a - g a) +
          f (MvPowerSeries.X 1) * (f b - g b) := by
        rw [hp]
        simp only [map_add, map_mul, ← hC, ← hX]
        ring
      rw [hsum, pow_succ']
      exact (I * I ^ n).add_mem (Ideal.mul_mem_mul (hfX 0) (ih a))
        (Ideal.mul_mem_mul (hfX 1) (ih b))
  ext p
  apply sub_eq_zero.mp
  apply IsHausdorff.haus (inferInstance : IsHausdorff I S)
  intro n
  simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hdifference n p

end WP.AlgebraicGeometry
