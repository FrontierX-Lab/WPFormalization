import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentLimit

/-! The geometric and numerical coefficient scales agree in moment variables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

variable {g n m : ℕ}

def momentCoefficient (d : Fin n → ℕ) (b : ℝ) :=
  b / ((∏ i, (oddFactorial (d i) : ℝ)) * (4 : ℝ) ^ (∑ i, d i))

theorem moment_monomial (d : Fin n → ℕ) (b : ℝ) (L : Fin n → ℝ) :
    b * (∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) =
      momentCoefficient d b * lengthPower d L := by
  have he (i : Fin n) : L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial) =
      momentPower (d i) (L i ^ 2 / 2) / ((oddFactorial (d i) : ℝ) * (4 : ℝ) ^ d i) := by
    rw [Numerical.even_scale, momentPower, pow_mul, div_pow]
    ring
  simp_rw [he]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    momentCoefficient, lengthPower, div_mul_eq_mul_div, mul_div_assoc]

theorem moment_coefficient_gap (P : PsiTheory) (h : Stable g n)
    (d : Fin n → ℕ) (hd : ∑ i, d i ≤ dimension g n) :
    momentCoefficient d (geometricBracket (cohomologyData g n) d) -
      momentCoefficient d (mixedBracket P g (List.ofFn d)) =
    (2 * Real.pi ^ 2) ^ (dimension g n - ∑ i, d i) *
      mixedGap P g (List.ofFn d) (dimension g n - ∑ i, d i) := by
  have ho : (∏ i, (oddFactorial (d i) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast oddFactorial_ne_zero _
  rw [momentCoefficient, momentCoefficient, ← sub_div, bracket_gap P d h hd, deficit,
    List.length_ofFn, List.sum_ofFn, div_eq_iff (mul_ne_zero ho (by positivity))]
  ring

variable {U : Type*} {l : Filter U} {s : U → Fin m → ℝ}

theorem geometric_box_limit (g : ℕ) (p : Fin m ↪ Fin n) (k : Fin m → ℕ)
    (hs : ∀ i, Tendsto (fun u => s u i) l (𝓝[>] 0)) :
    Tendsto (fun u => boxMoment (boundaryValue g n) p k (s u)) l
      (𝓝 (if ∑ i, k i ≤ dimension g n then (-1 : ℝ) ^ (∑ i, k i) *
        momentCoefficient (axisDegrees p k)
          (geometricBracket (cohomologyData g n) (axisDegrees p k)) else 0)) := by
  have h := box_expansion_limit (degreeTuples g n)
    (fun d => momentCoefficient d (geometricBracket (cohomologyData g n) d)) p k hs
  simp only [mem_degreeTuples_iff,axis_degree_sum] at h
  unfold boundaryValue
  simp only [moment_monomial]
  exact h

theorem numerical_box_limit (P : PsiTheory) (g : ℕ) (p : Fin m ↪ Fin n) (k : Fin m → ℕ)
    (hs : ∀ i, Tendsto (fun u => s u i) l (𝓝[>] 0)) :
    Tendsto (fun u => boxMoment (boundaryVolumeModel P g n) p k (s u)) l
      (𝓝 (if ∑ i, k i ≤ dimension g n then (-1 : ℝ) ^ (∑ i, k i) *
        momentCoefficient (axisDegrees p k)
          (mixedBracket P g (List.ofFn (axisDegrees p k))) else 0)) := by
  have h := box_expansion_limit (degreeTuples g n)
    (fun d => momentCoefficient d (mixedBracket P g (List.ofFn d))) p k hs
  simp only [mem_degreeTuples_iff,axis_degree_sum] at h
  unfold boundaryVolumeModel
  simp only [moment_monomial]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
