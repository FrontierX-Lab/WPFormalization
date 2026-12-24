import Papers.WP.Proof.Volumes.GrowingBoundaryMoments
/-! Probability normalization and coordinate moments of the literal
independent sinh(L/2)/(L/2) boundary weights. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsPrimitiveProof
open BoundaryConvolution

theorem boundary_probability_moments_proved (n : ℕ) (hn : 1 ≤ n) (L : Fin n → ℝ)
    (_hL : ∀ i, 0 ≤ L i) :
    (∀ d, 0 ≤ boundaryDegreeWeight n L d / ∏ i, boundaryFactor 0 (L i)) ∧
    HasSum (fun d => boundaryDegreeWeight n L d / ∏ i, boundaryFactor 0 (L i)) 1 ∧
    (∀ i : Fin n,
      Summable (fun d => (d i:ℝ)*((d i:ℝ)+1)*
        (boundaryDegreeWeight n L d / ∏ i, boundaryFactor 0 (L i))) ∧
      (∑' d, (d i:ℝ)*((d i:ℝ)+1)*
        (boundaryDegreeWeight n L d / ∏ i, boundaryFactor 0 (L i))) ≤ (L i)^2/8) ∧
    (∀ d : Fin n → ℕ,
      ((∑ i, d i):ℝ)*(((∑ i, d i):ℕ)+1) ≤
        (n:ℝ)*∑ i, (d i:ℝ)*((d i:ℝ)+1)) := by
  let Z : ℝ := ∏ i, boundaryFactor 0 (L i)
  have hB (i : Fin n) : 0 < boundaryFactor 0 (L i) :=
    lt_of_lt_of_le zero_lt_one (one_le_boundaryFactor 0 (L i))
  have hZ : 0 < Z := Finset.prod_pos (fun i _ => hB i)
  let w : Fin n → ℕ → ℝ := fun i => boundaryLengthCoefficient (L i)
  have hw (i : Fin n) : Summable (w i) := (boundaryLengthCoefficient_hasSum (L i)).summable
  have hwn (i : Fin n) (k : ℕ) : 0 ≤ w i k := boundaryLengthCoefficient_nonneg _ _
  have hsum (i : Fin n) : (∑' k : ℕ, w i k) = boundaryFactor 0 (L i) :=
    (boundaryLengthCoefficient_hasSum (L i)).tsum_eq
  have he (d : Fin n → ℕ) : boundaryDegreeWeight n L d = ∏ i, w i (d i) := rfl
  refine ⟨(fun d => div_nonneg (boundaryDegreeWeight_nonneg n L d) hZ.le),?_,?_,?_⟩
  · have ht := (boundaryDegreeWeight_summable n L).hasSum.div_const Z
    have hsumw : (∑' d, boundaryDegreeWeight n L d) = Z := boundaryDegreeWeight_tsum n L
    simpa only [hsumw,div_self hZ.ne'] using ht
  · intro i
    have hm := boundary_length_quadratic_moment (L i)
    have hc := boundary_coordinate_product_summable w hw hwn i hm.1
    constructor
    · convert hc.div_const Z using 1
      ext d
      rw [he]
      ring
    · have hnum : (∑' d : Fin n → ℕ, (d i:ℝ)*((d i:ℝ)+1)*boundaryDegreeWeight n L d) ≤
          (L i)^2/8*Z := by
        simp_rw [he]
        rw [boundary_coordinate_product_tsum w hw hwn i hm.1]
        simp_rw [hsum]
        calc
          _ ≤ ((L i)^2/8*boundaryFactor 0 (L i))*
              ∏ j ∈ Finset.univ.erase i, boundaryFactor 0 (L j) :=
            mul_le_mul_of_nonneg_right hm.2 (Finset.prod_nonneg (fun j _ => (hB j).le))
          _ = _ := by
            dsimp only [Z]
            rw [←Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
            ring
      have hex : (∑' d : Fin n → ℕ, (d i:ℝ)*((d i:ℝ)+1)*
          (boundaryDegreeWeight n L d/Z)) =
          (∑' d : Fin n → ℕ, (d i:ℝ)*((d i:ℝ)+1)*boundaryDegreeWeight n L d)/Z := by
        rw [←tsum_div_const]
        apply tsum_congr
        intro d
        ring
      rw [hex]
      exact (div_le_iff₀ hZ).2 hnum
  · intro d
    have ht := boundaryProfileMoment_le_coordinate_sum hn d
    let D : ℕ := ∑ i, d i
    change (D:ℝ)*((D:ℝ)+1) ≤
      (n:ℝ)*∑ i, (d i:ℝ)*((d i:ℝ)+1) at ht
    simpa only [D,Nat.cast_sum] using ht

end WP.V5.FoundationsPrimitiveProof
