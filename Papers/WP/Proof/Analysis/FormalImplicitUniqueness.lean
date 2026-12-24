import Papers.WP.Proof.HigherOrder.PolynomialSubstitution
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Formal uniqueness for an invertible implicit Jacobian

For the project's actual finite coefficient substitution, an invertible
`I - D_v Φ(0)` determines at most one zero-constant formal solution.
No triangularity, positivity or convergence hypothesis is needed. This is the
algebraic identification step in the analytic implicit-function theorem; it
does not by itself prove convergence or existence of an analytic branch.
-/

noncomputable section
namespace WP.Analysis
open WP.Majorant Matrix

/-- Finite substitution is linear in the multivariate input series. -/
def substitutionLinear {m : ℕ} (E : Fin m → PowerSeries ℝ) (j : ℕ) :
    MvPowerSeries (Option (Fin m)) ℝ →ₗ[ℝ] ℝ where
  toFun Φ := substitutionCoeff Φ E j
  map_add' Φ Ψ := substitutionCoeff_add Φ Ψ E j
  map_smul' a Φ := by
    unfold substitutionCoeff
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_ite, mul_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α hα
    split_ifs <;> ring

/-- The part of an input series linear in the unknown variables `v`. -/
def implicitLinearPart {m : ℕ} (Φ : MvPowerSeries (Option (Fin m)) ℝ) :
    MvPowerSeries (Option (Fin m)) ℝ :=
  ∑ l : Fin m, MvPowerSeries.monomial (Finsupp.single (some l) 1)
    (MvPowerSeries.coeff (Finsupp.single (some l) 1) Φ)

@[simp]
theorem implicitLinearPart_coeff {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (l : Fin m) :
    MvPowerSeries.coeff (Finsupp.single (some l) 1) (implicitLinearPart Φ) =
      MvPowerSeries.coeff (Finsupp.single (some l) 1) Φ := by
  classical
  simp [implicitLinearPart, MvPowerSeries.coeff_monomial,
    Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]

/-- Substitution evaluates the linear part by the usual matrix-vector formula. -/
theorem substitutionCoeff_linearPart {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (E : Fin m → PowerSeries ℝ)
    (hE : ∀ l, PowerSeries.coeff 0 (E l) = 0) (j : ℕ) :
    substitutionCoeff (implicitLinearPart Φ) E j =
      ∑ l : Fin m, MvPowerSeries.coeff (Finsupp.single (some l) 1) Φ *
        PowerSeries.coeff j (E l) := by
  classical
  change substitutionLinear E j (implicitLinearPart Φ) = _
  simp only [implicitLinearPart, map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  change substitutionCoeff _ E j = _
  rw [substitutionCoeff_monomial _ _ E hE j]
  simp [Finsupp.single_apply]

/-- If the unknown-variable linear coefficients vanish, substitution in degree
`j > 0` depends only on the strictly lower-degree coefficients. -/
theorem substitutionCoeff_congr_below_of_no_linear {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (U V : Fin m → PowerSeries ℝ)
    (hU : ∀ l, PowerSeries.coeff 0 (U l) = 0)
    (hV : ∀ l, PowerSeries.coeff 0 (V l) = 0)
    (hlinear : ∀ l, MvPowerSeries.coeff (Finsupp.single (some l) 1) Φ = 0)
    (j : ℕ) (hj : 0 < j) (hbelow : ∀ l, AgreeBelow j (U l) (V l)) :
    substitutionCoeff Φ U j = substitutionCoeff Φ V j := by
  by_cases hm : m = 0
  · subst m
    have hUV : U = V := funext fun i => Fin.elim0 i
    rw [hUV]
  · apply substitutionCoeff_congr_earlier j hj ⟨0, Nat.pos_of_ne_zero hm⟩ Φ U V hU hV
    · intro l hl
      exact hlinear l
    · intro l k hk
      rcases hk with hk | ⟨rfl, hl⟩
      · exact hbelow l k hk
      · exact (Nat.not_lt_zero l.val hl).elim

/-- Under agreement below degree `j`, the only difference in the degree-`j`
substitutions is the unknown-variable Jacobian applied to that degree. -/
theorem substitutionCoeff_sub_eq_linear {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (U V : Fin m → PowerSeries ℝ)
    (hU : ∀ l, PowerSeries.coeff 0 (U l) = 0)
    (hV : ∀ l, PowerSeries.coeff 0 (V l) = 0)
    (j : ℕ) (hj : 0 < j) (hbelow : ∀ l, AgreeBelow j (U l) (V l)) :
    substitutionCoeff Φ U j - substitutionCoeff Φ V j =
      (∑ l : Fin m, MvPowerSeries.coeff (Finsupp.single (some l) 1) Φ *
        PowerSeries.coeff j (U l)) -
      (∑ l : Fin m, MvPowerSeries.coeff (Finsupp.single (some l) 1) Φ *
        PowerSeries.coeff j (V l)) := by
  have hnl : ∀ l, MvPowerSeries.coeff (Finsupp.single (some l) 1)
      (Φ - implicitLinearPart Φ) = 0 := by
    intro l
    simp
  have h := substitutionCoeff_congr_below_of_no_linear
    (Φ - implicitLinearPart Φ) U V hU hV hnl j hj hbelow
  change substitutionLinear U j (Φ - implicitLinearPart Φ) =
    substitutionLinear V j (Φ - implicitLinearPart Φ) at h
  simp only [map_sub] at h
  change substitutionCoeff Φ U j - substitutionCoeff (implicitLinearPart Φ) U j =
    substitutionCoeff Φ V j - substitutionCoeff (implicitLinearPart Φ) V j at h
  rw [substitutionCoeff_linearPart Φ U hU j, substitutionCoeff_linearPart Φ V hV j] at h
  linarith

/-- A nonsingular implicit Jacobian gives uniqueness of the entire supplied
formal branch, for the exact finite substitution used by the majorant theorem.
This is independent of convergence and requires no triangularity. -/
theorem formal_implicit_unique {m : ℕ}
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ)
    (hjacobian : Matrix.det ((1 : Matrix (Fin m) (Fin m) ℝ) -
      Matrix.of (fun i l => MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i))) ≠ 0)
    (U V : Fin m → PowerSeries ℝ)
    (hUzero : ∀ i, PowerSeries.coeff 0 (U i) = 0)
    (hVzero : ∀ i, PowerSeries.coeff 0 (V i) = 0)
    (hUfixed : ∀ i j, PowerSeries.coeff j (U i) = substitutionCoeff (Φ i) U j)
    (hVfixed : ∀ i j, PowerSeries.coeff j (V i) = substitutionCoeff (Φ i) V j) :
    U = V := by
  have hcoeff : ∀ j i, PowerSeries.coeff j (U i) = PowerSeries.coeff j (V i) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j = 0
      · subst j
        intro i
        rw [hUzero, hVzero]
      · have heq := Matrix.mulVec_injective_of_det_ne_zero hjacobian
          (show ((1 : Matrix (Fin m) (Fin m) ℝ) -
            Matrix.of (fun i l => MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i))) *ᵥ
              (fun i => PowerSeries.coeff j (U i)) =
            ((1 : Matrix (Fin m) (Fin m) ℝ) -
            Matrix.of (fun i l => MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i))) *ᵥ
              (fun i => PowerSeries.coeff j (V i)) from by
            rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
            funext i
            have h := substitutionCoeff_sub_eq_linear (Φ i) U V hUzero hVzero j
              (Nat.pos_of_ne_zero hj) (fun l k hk => ih k hk l)
            rw [← hUfixed i j, ← hVfixed i j] at h
            change PowerSeries.coeff j (U i) -
                (∑ l, MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i) *
                  PowerSeries.coeff j (U l)) =
              PowerSeries.coeff j (V i) -
                (∑ l, MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i) *
                  PowerSeries.coeff j (V l))
            linarith)
        intro i
        exact congrFun heq i
  funext i
  ext j
  exact hcoeff j i

end WP.Analysis
