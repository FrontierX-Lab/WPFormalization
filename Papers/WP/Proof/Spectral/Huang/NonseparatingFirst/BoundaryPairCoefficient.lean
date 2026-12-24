import Papers.WP.Proof.Spectral.Huang.NonseparatingFirst.BoundaryWeightMoments
import Papers.WP.Proof.Volumes.FirstCorrection.SecondGenusZero
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact closed form of the first correction for two equal physical boundary lengths. -/

noncomputable section
namespace WP.V5.Spectral.NonseparatingFirstProof
open WP WP.HigherOrder Set

private def positiveDegree (k : ℕ) : ℝ := if 0 < k then 1 else 0

private lemma product_hasSum_of_nonneg {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hfn : ∀ k, 0 ≤ f k) (hgn : ∀ k, 0 ≤ g k) :
    HasSum (fun d : ℕ × ℕ => f d.1 * g d.2) (a * b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hfn hgn)

private lemma pair_corrected_moments (n : ℕ) (x : ℝ) :
    let F := boundaryFactor 0 x
    let c := Real.cosh (x / 2)
    let w := boundaryLengthCoefficient x
    let M := (c - F) / 2
    let N := ((x / 2) * Real.sinh (x / 2) - c + F) / 4
    HasSum (fun d : ℕ × ℕ =>
      let q := (d.1 : ℝ) + (d.2 : ℝ)
      let r := positiveDegree d.1 + positiveDegree d.2
      (q ^ 2 + ((n : ℝ) - 1 / 2) * q + r * (r + 1 - 2 * (n : ℝ)) / 4) * (w d.1 * w d.2))
      (2 * (N * F + M ^ 2) + ((n : ℝ) - 1 / 2) * (2 * M * F) +
        (1 - (n : ℝ)) * F * (F - 1) + (F - 1)^2 / 2) := by
  dsimp only
  let w := boundaryLengthCoefficient x
  let f := fun k : ℕ => (k : ℝ) * w k
  let g := fun k : ℕ => (k : ℝ)^2 * w k
  let i := fun k : ℕ => positiveDegree k * w k
  have hwn : ∀ k, 0 ≤ w k := boundaryLengthCoefficient_nonneg x
  have hfn : ∀ k, 0 ≤ f k := fun k => mul_nonneg (Nat.cast_nonneg _) (hwn k)
  have hgn : ∀ k, 0 ≤ g k := fun k => mul_nonneg (sq_nonneg _) (hwn k)
  have hi₂ (k : ℕ) : positiveDegree k ^ 2 = positiveDegree k := by
    by_cases hk : 0 < k <;> simp [positiveDegree, hk]
  have hin : ∀ k, 0 ≤ i k := by
    intro k
    apply mul_nonneg _ (hwn k)
    by_cases hk : 0 < k <;> simp [positiveDegree, hk]
  have hw := boundaryLengthCoefficient_hasSum x
  have hf := boundary_weight_first_moment x
  have hg := boundary_weight_second_moment x
  have hi : HasSum i (boundaryFactor 0 x - 1) := boundary_weight_positive_degree x
  have h11 := product_hasSum_of_nonneg hf hf hfn hfn
  have h20 := product_hasSum_of_nonneg hg hw hgn hwn
  have h02 := product_hasSum_of_nonneg hw hg hwn hgn
  have h10 := product_hasSum_of_nonneg hf hw hfn hwn
  have h01 := product_hasSum_of_nonneg hw hf hwn hfn
  have hi0 := product_hasSum_of_nonneg hi hw hin hwn
  have h0i := product_hasSum_of_nonneg hw hi hwn hin
  have hii := product_hasSum_of_nonneg hi hi hin hin
  have hq2 := (h20.add h02).add (h11.mul_left 2)
  have hq := (h10.add h01).mul_left ((n : ℝ) - 1 / 2)
  have hr := ((hi0.add h0i).mul_left ((1 - (n : ℝ)) / 2)).add (hii.mul_left (1/2))
  convert hq2.add hq |>.add hr using 1
  · ext d
    change _ * (w d.1 * w d.2) =
      (g d.1 * w d.2 + w d.1 * g d.2 + 2 * (f d.1 * f d.2)) +
        ((n : ℝ) - 1 / 2) * (f d.1 * w d.2 + w d.1 * f d.2) +
        ((1 - (n : ℝ)) / 2 * (i d.1 * w d.2 + w d.1 * i d.2) + (1 / 2) * (i d.1 * i d.2))
    dsimp [f, g, i]
    rw [show (positiveDegree d.1 + positiveDegree d.2) *
        (positiveDegree d.1 + positiveDegree d.2 + 1 - 2 * (n : ℝ)) / 4 =
        (positiveDegree d.1 ^ 2 + positiveDegree d.2 ^ 2 + 2 * positiveDegree d.1 * positiveDegree d.2 +
          (1 - 2 * (n : ℝ)) * (positiveDegree d.1 + positiveDegree d.2)) / 4 by ring,
      hi₂, hi₂]
    ring
  · ring

private lemma degreeCorrection_pair_zero (n j k : ℕ) :
    -degreeCorrection (List.replicate n 0 ++ [j, k]) 0 / 2 =
      -(let q := (j : ℝ) + (k : ℝ); let r := positiveDegree j + positiveDegree k
        q ^ 2 + ((n : ℝ) - 1 / 2) * q + r * (r + 1 - 2 * (n : ℝ)) / 4) / Real.pi ^ 2 := by
  have hp : (0 : ℝ) < Real.pi ^ 2 := by positivity
  unfold degreeCorrection
  simp only [List.sum_append, List.sum_replicate, nsmul_zero, zero_add, List.sum_cons, List.sum_nil,
    add_zero, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    Nat.cast_add, Nat.cast_one, a_zero, A_zero_parameter, Theta_zero_parameter,
    moment_one_zero_for_coefficients]
  simp only [List.filter_append, List.filter_replicate, show decide (0 < (0 : ℕ)) = false by decide,
    Bool.false_eq_true, ite_false, List.nil_append]
  by_cases hj : 0 < j <;> by_cases hk : 0 < k <;>
    simp [positiveDegree, hj, hk, Nat.cast_add] <;>
    field_simp [hp.ne'] <;> ring

lemma boundary_pair_combined_first_coefficient (n : ℕ) (x : ℝ) :
    ((3 - 2 * (n : ℝ)) / Real.pi ^ 2) * boundaryFactor 0 x ^ 2 +
      (∑' d : Fin 2 → ℕ,
        (-degreeCorrection (List.replicate n 0 ++ List.ofFn d) 0 / 2) *
          boundaryDegreeWeight 2 (fun _ => x) d) =
      ((2 - (n : ℝ)) * boundaryFactor 0 x * (Real.cosh (x / 2) + 1) -
        Real.cosh (x / 2)^2) / Real.pi ^ 2 := by
  let z := x / 2
  let F := boundaryFactor 0 x
  let c := Real.cosh z
  let M := (c - F) / 2
  let N := (z * Real.sinh z - c + F) / 4
  let B := 2 * (N * F + M ^ 2) + ((n : ℝ) - 1 / 2) * (2 * M * F) +
      (1 - (n : ℝ)) * F * (F - 1) + (F - 1)^2 / 2
  have hB := (pair_corrected_moments n x).mul_left (-(Real.pi ^ 2)⁻¹)
  have heq : (∑' d : Fin 2 → ℕ,
        (-degreeCorrection (List.replicate n 0 ++ List.ofFn d) 0 / 2) *
          boundaryDegreeWeight 2 (fun _ => x) d) = -B / Real.pi ^ 2 := by
    let e := (finTwoArrowEquiv ℕ).symm
    have h := e.tsum_eq (fun d : Fin 2 → ℕ =>
      (-degreeCorrection (List.replicate n 0 ++ List.ofFn d) 0 / 2) *
        boundaryDegreeWeight 2 (fun _ => x) d)
    rw [← h]
    have h' : HasSum (fun d : ℕ × ℕ =>
        (-degreeCorrection (List.replicate n 0 ++ List.ofFn (e d)) 0 / 2) *
          boundaryDegreeWeight 2 (fun _ => x) (e d)) (-B / Real.pi ^ 2) := by
      convert hB using 1
      · ext d
        dsimp [e, finTwoArrowEquiv]
        simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          boundaryDegreeWeight, Fin.prod_univ_two]
        change (-degreeCorrection (List.replicate n 0 ++ [d.1, d.2]) 0 / 2) *
          (boundaryLengthCoefficient x d.1 * boundaryLengthCoefficient x d.2) = _
        rw [degreeCorrection_pair_zero]
        ring
      · dsimp [B, N, M, c, z, F]
        ring
    exact h'.tsum_eq
  rw [heq]
  have hs : z * F = Real.sinh z := by
    dsimp [z, F]
    rw [(boundary_factor_endpoints x).1]
    by_cases hx : x = 0
    · simp [hx]
    · rw [ite_eq_right hx, mul_div_cancel₀ _ (div_ne_zero hx (by norm_num))]
  have hc : c ^ 2 - Real.sinh z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z
  have hZF : z * Real.sinh z * F = c ^ 2 - 1 := by
    rw [mul_right_comm, hs]
    nlinarith only [hc]
  change (3 - 2 * (n : ℝ)) / Real.pi ^ 2 * F ^ 2 + -B / Real.pi ^ 2 =
      ((2 - (n : ℝ)) * F * (c + 1) - c ^ 2) / Real.pi ^ 2
  field_simp [Real.pi_ne_zero]
  dsimp only [B, N, M]
  linear_combination -1 / 2 * hZF

end WP.V5.Spectral.NonseparatingFirstProof
