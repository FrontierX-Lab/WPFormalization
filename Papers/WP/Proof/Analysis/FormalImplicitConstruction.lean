import Papers.WP.Proof.Analysis.FormalImplicitUniqueness
import Papers.WP.Proof.HigherOrder.MajorantConstruction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Formal construction for a nonsingular implicit system

Removing the unknown-variable linear part and multiplying by the inverse
implicit Jacobian gives a system with zero unknown-variable linear part.
The existing well-founded coefficient construction then applies. This proves
formal existence and uniqueness, without assuming convergence or positivity.
-/

noncomputable section
namespace WP.Analysis
open Matrix WP.Majorant

/-- The exact matrix in the analytic implicit-function obligation. -/
def implicitJacobian {m : ℕ} (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  1 - Matrix.of (fun i l => MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i))

/-- Preconditioning removes the unknown-variable linear part. -/
def normalizedImplicitInput {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ) (i : Fin m) :
    MvPowerSeries (Option (Fin m)) ℝ :=
  ∑ k, (implicitJacobian Φ)⁻¹ i k • (Φ k - implicitLinearPart (Φ k))

@[simp]
theorem implicitLinearPart_constant {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) :
    MvPowerSeries.coeff 0 (implicitLinearPart Φ) = 0 := by
  classical
  simp only [implicitLinearPart, map_sum]
  apply Finset.sum_eq_zero
  intro l hl
  have hs : Finsupp.single (some l) (1 : ℕ) ≠ (0 : Option (Fin m) →₀ ℕ) := by simp
  rw [MvPowerSeries.coeff_monomial, ite_eq_right (Ne.symm hs)]

@[simp]
theorem normalizedImplicitInput_linear {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ) (i l : Fin m) :
    MvPowerSeries.coeff (Finsupp.single (some l) 1) (normalizedImplicitInput Φ i) = 0 := by
  simp [normalizedImplicitInput]

@[simp]
theorem normalizedImplicitInput_constant {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ)
    (hzero : ∀ i, MvPowerSeries.coeff 0 (Φ i) = 0) (i : Fin m) :
    MvPowerSeries.coeff 0 (normalizedImplicitInput Φ i) = 0 := by
  simp only [normalizedImplicitInput, map_sum, map_smul, map_sub,
    implicitLinearPart_constant, hzero, sub_self, smul_zero, Finset.sum_const_zero]

/-- Preconditioning commutes with the exact finite coefficient substitution. -/
theorem substitutionCoeff_normalizedImplicitInput {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ) (U : Fin m → PowerSeries ℝ)
    (hUzero : ∀ i, PowerSeries.coeff 0 (U i) = 0) (i : Fin m) (j : ℕ) :
    substitutionCoeff (normalizedImplicitInput Φ i) U j =
      ∑ k, (implicitJacobian Φ)⁻¹ i k *
        (substitutionCoeff (Φ k) U j -
          ∑ l, MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ k) *
            PowerSeries.coeff j (U l)) := by
  change substitutionLinear U j (normalizedImplicitInput Φ i) = _
  simp only [normalizedImplicitInput, map_sum, map_smul, map_sub,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  change _ * (substitutionCoeff (Φ k) U j - substitutionCoeff (implicitLinearPart (Φ k)) U j) = _
  rw [substitutionCoeff_linearPart (Φ k) U hUzero j]

/-- Normalization preserves the supplied formal fixed-point equations. -/
theorem normalizedImplicitInput_fixed_iff {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ)
    (hjacobian : (implicitJacobian Φ).det ≠ 0)
    (U : Fin m → PowerSeries ℝ) (hUzero : ∀ i, PowerSeries.coeff 0 (U i) = 0) :
    formalFixedPoint (normalizedImplicitInput Φ) U ↔ formalFixedPoint Φ U := by
  let L : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of (fun i l => MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i))
  let A := implicitJacobian Φ
  have hA : A = 1 - L := rfl
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hjacobian
  constructor
  · intro h i j
    let v : Fin m → ℝ := fun k => PowerSeries.coeff j (U k)
    let f : Fin m → ℝ := fun k => substitutionCoeff (Φ k) U j
    have hv : v = A⁻¹ *ᵥ (f - L *ᵥ v) := by
      funext k
      simpa only [v, f, A, L, Matrix.mulVec, dotProduct, Pi.sub_apply, Matrix.of_apply] using
        (h k j).trans (substitutionCoeff_normalizedImplicitInput Φ U hUzero k j)
    have hav : A *ᵥ v = f - L *ᵥ v := by
      conv_lhs => rw [hv]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
    rw [hA, Matrix.sub_mulVec, Matrix.one_mulVec] at hav
    have hvf : v = f := sub_left_injective hav
    exact congrFun hvf i
  · intro h i j
    let v : Fin m → ℝ := fun k => PowerSeries.coeff j (U k)
    have hsum : (fun k => substitutionCoeff (Φ k) U j) = v :=
      funext fun k => (h k j).symm
    have hv : A⁻¹ *ᵥ (v - L *ᵥ v) = v := by
      have he : v - L *ᵥ v = A *ᵥ v := by
        rw [hA, Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
    rw [substitutionCoeff_normalizedImplicitInput Φ U hUzero i j]
    change v i = (A⁻¹ *ᵥ ((fun k => substitutionCoeff (Φ k) U j) - L *ᵥ v)) i
    rw [hsum, hv]

/-- The formal implicit-function theorem for the project's finite substitution.
The Jacobian assumption is the original nonsingularity condition; no
triangularity, sign or analytic convergence hypothesis is added. -/
theorem formal_implicit_exists_unique {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ)
    (hzero : ∀ i, MvPowerSeries.coeff 0 (Φ i) = 0)
    (hjacobian : Matrix.det ((1 : Matrix (Fin m) (Fin m) ℝ) -
      Matrix.of (fun i l => MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i))) ≠ 0) :
    ∃! U : Fin m → PowerSeries ℝ, zeroConstant U ∧ formalFixedPoint Φ U := by
  obtain ⟨U, hUzero, hUfixed⟩ := formal_exists (normalizedImplicitInput Φ)
    (normalizedImplicitInput_constant Φ hzero)
    (fun i l _ => normalizedImplicitInput_linear Φ i l)
  have hU : formalFixedPoint Φ U :=
    (normalizedImplicitInput_fixed_iff Φ hjacobian U hUzero).mp hUfixed
  refine ⟨U, ⟨hUzero, hU⟩, ?_⟩
  intro V hV
  exact formal_implicit_unique Φ hjacobian V U hV.1 hUzero hV.2 hU


/-- Absolute coefficient convergence at a positive radius is equivalent to
summability of the corresponding signed weighted coefficients. -/
theorem weightedCoeff_summable_iff {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun α => |MvPowerSeries.coeff α Φ| * r ^ multiDegree α) ↔
      Summable (fun α => MvPowerSeries.coeff α Φ * r ^ multiDegree α) := by
  simpa only [abs_mul, abs_pow, abs_of_nonneg hr] using
    (summable_abs_iff (f := fun α => MvPowerSeries.coeff α Φ * r ^ multiDegree α))

/-- The removed linear part has finite support, so it converges absolutely at
every nonnegative radius. -/
theorem implicitLinearPart_summable {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (r : ℝ) (hr : 0 ≤ r) :
    Summable (fun α => |MvPowerSeries.coeff α (implicitLinearPart Φ)| * r ^ multiDegree α) := by
  classical
  apply (weightedCoeff_summable_iff _ r hr).mpr
  have hmono (l : Fin m) : Summable (fun α : Option (Fin m) →₀ ℕ =>
      MvPowerSeries.coeff α (MvPowerSeries.monomial (Finsupp.single (some l) 1)
        (MvPowerSeries.coeff (Finsupp.single (some l) 1) Φ)) * r ^ multiDegree α) := by
    apply summable_of_ne_finset_zero (s := {Finsupp.single (some l) 1})
    intro α hα
    have hne : α ≠ Finsupp.single (some l) 1 := by simpa using hα
    rw [MvPowerSeries.coeff_monomial_ne hne, zero_mul]
  simpa only [implicitLinearPart, map_sum, Finset.sum_mul] using
    (summable_sum (s := Finset.univ) (fun l _ => hmono l))

/-- Preconditioning preserves the exact positive radius of absolute
multivariate coefficient convergence from the original implicit theorem. -/
theorem normalizedImplicitInput_summable {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hconv : ∀ i, Summable (fun α => |MvPowerSeries.coeff α (Φ i)| * r ^ multiDegree α))
    (i : Fin m) :
    Summable (fun α => |MvPowerSeries.coeff α (normalizedImplicitInput Φ i)| *
      r ^ multiDegree α) := by
  apply (weightedCoeff_summable_iff _ r hr).mpr
  have hterm (k : Fin m) : Summable (fun α => (implicitJacobian Φ)⁻¹ i k *
      (MvPowerSeries.coeff α (Φ k) * r ^ multiDegree α -
        MvPowerSeries.coeff α (implicitLinearPart (Φ k)) * r ^ multiDegree α)) := by
    exact (((weightedCoeff_summable_iff (Φ k) r hr).mp (hconv k)).sub
      ((weightedCoeff_summable_iff _ r hr).mp
        (implicitLinearPart_summable (Φ k) r hr))).mul_left _
  simpa only [normalizedImplicitInput, map_sum, map_smul, map_sub,
    smul_eq_mul, Finset.sum_mul, sub_mul, mul_sub, mul_assoc] using
    (summable_sum (s := Finset.univ) (fun k _ => hterm k))

end WP.Analysis
