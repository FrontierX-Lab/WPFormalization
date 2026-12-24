import Papers.WP.Proof.AlgebraicGeometry.ActualGenusOnePoleFiltration

/-! The primitive cubic reduces the third Veronese pole pieces to ordinary monomials. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- Products of at most the prescribed number of the two affine generators. -/
def actualPoleOrdinaryMonomials (x y : B) (m : ℕ) : Set B :=
  {f | ∃ a b : ℕ, a + b ≤ m ∧ f = x ^ a * y ^ b}

private theorem poleCubic_mem_ordinaryTwo (x y : B) (c : Fin 5 → K)
    (hCubic : ∑ i, c i • (![1, x, y, x ^ 2, x * y] : Fin 5 → B) i = y ^ 2 - x ^ 3) :
    x ^ 3 ∈ Submodule.span K (actualPoleOrdinaryMonomials x y 2) := by
  let S := Submodule.span K (actualPoleOrdinaryMonomials x y 2)
  let w : Fin 5 → B := ![1, x, y, x ^ 2, x * y]
  have hTerm (i : Fin 5) : w i ∈ S := by
    apply Submodule.subset_span
    fin_cases i
    · exact ⟨0,0,by decide,by simp [w]⟩
    · exact ⟨1,0,by decide,by simp [w]⟩
    · exact ⟨0,1,by decide,by simp [w]⟩
    · exact ⟨2,0,by decide,by simp [w]⟩
    · exact ⟨1,1,by decide,by simp [w]⟩
  have hSum : ∑ i, c i • w i ∈ S := S.sum_mem fun i _ => S.smul_mem _ (hTerm i)
  have hY : y ^ 2 ∈ S := Submodule.subset_span ⟨0,2,by decide,by simp⟩
  have h := S.sub_mem hY hSum
  change y ^ 2 - ∑ i, c i • (![1, x, y, x ^ 2, x * y] : Fin 5 → B) i ∈ S at h
  rwa [hCubic, sub_sub_cancel] at h

set_option maxHeartbeats 650000 in
-- The strong induction follows the degree of the two original coordinate monomials.
private theorem weightedMonomial_mem_ordinary (x y : B)
    (hCube : x ^ 3 ∈ Submodule.span K (actualPoleOrdinaryMonomials x y 2)) (m : ℕ) :
    ∀ a b : ℕ, 2 * a + 3 * b ≤ 3 * m →
      x ^ a * y ^ b ∈ Submodule.span K (actualPoleOrdinaryMonomials x y m) := by
  have hMain (n : ℕ) : ∀ a b : ℕ, a + b = n → 2 * a + 3 * b ≤ 3 * m →
        x ^ a * y ^ b ∈ Submodule.span K (actualPoleOrdinaryMonomials x y m) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hLength hWeight
      by_cases hBound : a + b ≤ m
      · exact Submodule.subset_span ⟨a,b,hBound,rfl⟩
      have ha : 3 ≤ a := by omega
      let R := Submodule.span K (actualPoleOrdinaryMonomials x y 2)
      let S := Submodule.span K (actualPoleOrdinaryMonomials x y m)
      let L : B →ₗ[K] B :=
        { toFun := fun z => x ^ (a - 3) * y ^ b * z
          map_add' := fun z w => mul_add _ z w
          map_smul' := fun r z => mul_smul_comm r (x ^ (a - 3) * y ^ b) z }
      have hMap : R.map L ≤ S := by
        rw [Submodule.map_le_iff_le_comap]
        apply Submodule.span_le.mpr
        rintro _ ⟨i,j,hij,rfl⟩
        have hSmall : a - 3 + i + (b + j) < n := by omega
        have hNewWeight : 2 * (a - 3 + i) + 3 * (b + j) ≤ 3 * m := by omega
        have h := ih (a - 3 + i + (b + j)) hSmall (a - 3 + i) (b + j) rfl hNewWeight
        change x ^ (a - 3) * y ^ b * (x ^ i * y ^ j) ∈ S
        rw [pow_add, pow_add] at h
        convert h using 1
        ac_rfl
      have hProd : L (x ^ 3) = x ^ a * y ^ b := by
        change x ^ (a - 3) * y ^ b * x ^ 3 = x ^ a * y ^ b
        calc
          _ = x ^ (a - 3 + 3) * y ^ b := by rw [pow_add]; ac_rfl
          _ = _ := by rw [Nat.sub_add_cancel ha]
      exact hMap ⟨x ^ 3,hCube,hProd⟩
  intro a b hWeight
  exact hMain (a + b) a b rfl hWeight

/-- Weight at most three times the degree gives ordinary generation in that degree. -/
theorem actualPoleWeightSpan_le_ordinary_of_primitiveCubic (x y : B) (c : Fin 5 → K)
    (hCubic : ∑ i, c i • (![1, x, y, x ^ 2, x * y] : Fin 5 → B) i = y ^ 2 - x ^ 3) (m : ℕ) :
    Submodule.span K (actualPoleWeightMonomials x y (3 * m)) ≤
      Submodule.span K (actualPoleOrdinaryMonomials x y m) := by
  have h := weightedMonomial_mem_ordinary x y (poleCubic_mem_ordinaryTwo x y c hCubic) m
  apply Submodule.span_le.mpr
  rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
  · simpa using h a 0 (by simpa using ha)
  · simpa using h a 1 (by simpa using ha)

end WP.AlgebraicGeometry.MarkedCurves
