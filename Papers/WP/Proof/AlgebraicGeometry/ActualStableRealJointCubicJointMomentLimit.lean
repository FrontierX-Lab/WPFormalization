import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentExpansion

/-! The moment limit extracts precisely the padded multi-index. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

variable {g n m : ℕ}

def axisDegrees (p : Fin m ↪ Fin n) (k : Fin m → ℕ) := Function.extend p k 0

theorem axis_degree_sum (p : Fin m ↪ Fin n) (k : Fin m → ℕ) :
    ∑ i, axisDegrees p k i = ∑ i, k i := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image p)),
    Finset.sum_image p.injective.injOn]
  · simp [axisDegrees, p.injective.extend_apply]
  intro i _ hi
  have hn : ¬∃ j, p j = i := by simpa using hi
  rw [axisDegrees, Function.extend_apply' k _ _ hn, Pi.zero_apply]

theorem axis_outside_one (p : Fin m ↪ Fin n) (k : Fin m → ℕ) :
    axisOutside p (axisDegrees p k) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases hi : i ∈ Set.range p
  · exact ite_eq_left hi
  rw [ite_eq_right hi,axisDegrees,Function.extend_apply' k _ _ hi,Pi.zero_apply]
  simp [momentPower]

private theorem axis_nonmatching (p : Fin m ↪ Fin n) (k : Fin m → ℕ) {d : Fin n → ℕ}
    (hd : d ≠ axisDegrees p k) (c : ℝ) :
    c * axisOutside p d * ∏ i, (if d (p i) = k i then (-1 : ℝ)^k i else 0) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  by_cases h : i ∈ Set.range p
  · obtain ⟨j,rfl⟩ := h
    rw [axisDegrees,p.injective.extend_apply] at hi
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hi), mul_zero]
  rw [axisDegrees,Function.extend_apply' k _ _ h,Pi.zero_apply] at hi
  have he : axisOutside p d = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [ite_eq_right h,momentPower,zero_pow hi,zero_div]
  rw [he,mul_zero,zero_mul]

variable {U : Type*} {l : Filter U} {s : U → Fin m → ℝ}

theorem box_expansion_limit (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℝ)
    (p : Fin m ↪ Fin n) (k : Fin m → ℕ)
    (hs : ∀ i, Tendsto (fun u => s u i) l (𝓝[>] 0)) :
    Tendsto (fun u => boxMoment (fun L => ∑ d ∈ S, c d * lengthPower d L) p k (s u)) l
      (𝓝 (if axisDegrees p k ∈ S then (-1 : ℝ) ^ (∑ i, k i) * c (axisDegrees p k) else 0)) := by
  have h := tendsto_finsetSum S fun d _ =>
    (tendsto_finsetProd Finset.univ fun i _ =>
      (power_layer_limit (d (p i)) (k i)).comp (hs i)).const_mul (c d * axisOutside p d)
  by_cases hd : axisDegrees p k ∈ S
  · rw [Finset.sum_eq_single_of_mem _ hd (fun d _ h => axis_nonmatching p k h (c d)),
      axis_outside_one, mul_one] at h
    simp only [axisDegrees,p.injective.extend_apply,ite_true,Finset.prod_pow_eq_pow_sum] at h
    rw [ite_eq_left hd, mul_comm]
    simp_rw [box_expansion]
    exact h
  rw [Finset.sum_eq_zero (fun d h => axis_nonmatching p k (fun e => hd (e ▸ h)) (c d))] at h
  rw [ite_eq_right hd]
  simp_rw [box_expansion]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
