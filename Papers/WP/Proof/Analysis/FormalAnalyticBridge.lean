import Papers.WP.Proof.Analysis.FormalImplicitConstruction
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# Analytic realization of absolutely convergent multivariate formal series

Each homogeneous layer is represented by an explicit continuous multilinear
map. Its norm is bounded by the sum of the absolute coefficients of that
layer, so the original weighted coefficient convergence supplies a positive
multilinear convergence radius. No analytic implicit-function result is used.
-/

noncomputable section
namespace WP.Analysis
open WP.Majorant
open scoped BigOperators NNReal ENNReal
set_option maxHeartbeats 1200000

/-- Product of specified coordinates, with a separate vector in every slot. -/
def coordinateProduct {m n : ℕ} (s : Fin n → Option (Fin m)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Option (Fin m) → ℝ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (s j))

@[simp]
theorem coordinateProduct_apply {m n : ℕ} (s : Fin n → Option (Fin m))
    (v : Fin n → Option (Fin m) → ℝ) :
    coordinateProduct s v = ∏ j, v j (s j) := rfl

/-- Coordinate products have operator norm at most one, also in degree zero. -/
theorem norm_coordinateProduct_le {m n : ℕ} (s : Fin n → Option (Fin m)) :
    ‖coordinateProduct s‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num)
  intro v
  rw [coordinateProduct_apply, one_mul, norm_prod]
  gcongr with j
  exact norm_le_pi_norm (v j) (s j)

/-- On the diagonal, a list of coordinate slots is the product of that list. -/
theorem coordinateProduct_list_diagonal {m : ℕ} (l : List (Option (Fin m)))
    (x : Option (Fin m) → ℝ) :
    coordinateProduct l.get (fun _ => x) = (l.map x).prod := by
  rw [coordinateProduct_apply, ← List.prod_ofFn]
  congr 1
  change List.ofFn (x ∘ l.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- Repeated coordinate slots have the intended commutative monomial value. -/
theorem factors_real_prod {m : ℕ} (α : Option (Fin m) →₀ ℕ)
    (x : Option (Fin m) → ℝ) :
    ((factors α).map x).prod = ∏ s, x s ^ α s := by
  classical
  have h : ((factors α).map x).prod = α.prod (fun s n => x s ^ n) := by
    simp [factors, List.flatMap_def, List.map_map, Finsupp.prod]
  rw [h, Finsupp.prod_fintype]
  exact fun s => pow_zero _

/-- The finite set of all exponent vectors of total degree `n`. -/
def degreeIndices (m n : ℕ) : Finset (Option (Fin m) →₀ ℕ) :=
  Finset.finsuppAntidiag Finset.univ n

@[simp]
theorem mem_degreeIndices {m n : ℕ} (α : Option (Fin m) →₀ ℕ) :
    α ∈ degreeIndices m n ↔ multiDegree α = n := by
  simp [degreeIndices, Finset.mem_finsuppAntidiag, multiDegree_eq_sum]

/-- A monomial of degree `n` as an `n`-linear map, with its explicit slot order. -/
def monomialMultilinear {m n : ℕ} (α : Option (Fin m) →₀ ℕ)
    (hα : multiDegree α = n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Option (Fin m) → ℝ) ℝ :=
  ContinuousMultilinearMap.domDomCongr
    (finCongr ((factors_length α).trans hα))
    (coordinateProduct (factors α).get)

@[simp]
theorem monomialMultilinear_diagonal {m n : ℕ} (α : Option (Fin m) →₀ ℕ)
    (hα : multiDegree α = n) (x : Option (Fin m) → ℝ) :
    monomialMultilinear α hα (fun _ => x) = ∏ s, x s ^ α s := by
  rw [monomialMultilinear, ContinuousMultilinearMap.domDomCongr_apply,
    coordinateProduct_list_diagonal, factors_real_prod]

/-- The norm bound is independent of the choice of ordering of repeated slots. -/
theorem norm_monomialMultilinear_le {m n : ℕ} (α : Option (Fin m) →₀ ℕ)
    (hα : multiDegree α = n) : ‖monomialMultilinear α hα‖ ≤ 1 := by
  rw [monomialMultilinear, ContinuousMultilinearMap.norm_domDomCongr]
  exact norm_coordinateProduct_le _

/-- Concrete multilinear series associated to the original multivariate formal
coefficients, grouped by total degree. -/
def formalMultilinearOfMv {m : ℕ} (Φ : MvPowerSeries (Option (Fin m)) ℝ) :
    FormalMultilinearSeries ℝ (Option (Fin m) → ℝ) ℝ := fun n =>
  ∑ α ∈ (degreeIndices m n).attach, MvPowerSeries.coeff α.val Φ •
    monomialMultilinear α.val ((mem_degreeIndices α.val).mp α.property)

/-- Every homogeneous diagonal is exactly the original monomial sum. -/
theorem formalMultilinearOfMv_diagonal {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (n : ℕ) (x : Option (Fin m) → ℝ) :
    formalMultilinearOfMv Φ n (fun _ => x) =
      ∑ α ∈ degreeIndices m n, MvPowerSeries.coeff α Φ * ∏ s, x s ^ α s := by
  simp only [formalMultilinearOfMv, sum_apply,
    smul_apply, monomialMultilinear_diagonal, smul_eq_mul]
  exact Finset.sum_attach (degreeIndices m n)
    (fun α => MvPowerSeries.coeff α Φ * ∏ s, x s ^ α s)

/-- Each homogeneous multilinear norm is controlled by its coefficient mass. -/
theorem norm_formalMultilinearOfMv_le {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (n : ℕ) :
    ‖formalMultilinearOfMv Φ n‖ ≤
      ∑ α ∈ degreeIndices m n, |MvPowerSeries.coeff α Φ| := by
  unfold formalMultilinearOfMv
  calc
    _ ≤ ∑ α ∈ (degreeIndices m n).attach,
        ‖MvPowerSeries.coeff α.val Φ •
          monomialMultilinear α.val ((mem_degreeIndices α.val).mp α.property)‖ := norm_sum_le _ _
    _ ≤ ∑ α ∈ (degreeIndices m n).attach, |MvPowerSeries.coeff α.val Φ| := by
      apply Finset.sum_le_sum
      intro α hα
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_monomialMultilinear_le _ _)
    _ = _ := Finset.sum_attach (degreeIndices m n) (fun α => |MvPowerSeries.coeff α Φ|)

/-- The original radius of absolute multivariate coefficient convergence is a
lower bound for the radius of the concrete multilinear expansion. -/
theorem formalMultilinearOfMv_radius_ge {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (r : ℝ≥0)
    (hconv : Summable (fun α => |MvPowerSeries.coeff α Φ| * (r : ℝ) ^ multiDegree α)) :
    (r : ℝ≥0∞) ≤ (formalMultilinearOfMv Φ).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound
    (formalMultilinearOfMv Φ) (∑' α, |MvPowerSeries.coeff α Φ| * (r : ℝ) ^ multiDegree α)
  intro n
  calc
    ‖formalMultilinearOfMv Φ n‖ * (r : ℝ) ^ n ≤
        (∑ α ∈ degreeIndices m n, |MvPowerSeries.coeff α Φ|) * (r : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (norm_formalMultilinearOfMv_le Φ n) (by positivity)
    _ = ∑ α ∈ degreeIndices m n,
        |MvPowerSeries.coeff α Φ| * (r : ℝ) ^ multiDegree α := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro α hα
      rw [(mem_degreeIndices α).mp hα]
    _ ≤ _ := hconv.sum_le_tsum _ (fun _ _ => by positivity)

/-- Analytic realization with an explicitly proved positive convergence radius.
This supplies the analytic input of the implicit theorem; it does not yet
identify coefficients of a composed implicit branch. -/
theorem formalMultilinearOfMv_hasFPowerSeriesAt {m : ℕ}
    (Φ : MvPowerSeries (Option (Fin m)) ℝ) (r : ℝ) (hr : 0 < r)
    (hconv : Summable (fun α => |MvPowerSeries.coeff α Φ| * r ^ multiDegree α)) :
    HasFPowerSeriesAt (formalMultilinearOfMv Φ).sum (formalMultilinearOfMv Φ) 0 := by
  let rnn : ℝ≥0 := ⟨r, hr.le⟩
  have hrad := formalMultilinearOfMv_radius_ge Φ rnn hconv
  have hpos : (0 : ℝ≥0∞) < (rnn : ℝ≥0∞) := by
    exact_mod_cast hr
  exact ((formalMultilinearOfMv Φ).hasFPowerSeriesOnBall (hpos.trans_le hrad)).hasFPowerSeriesAt

end WP.Analysis
