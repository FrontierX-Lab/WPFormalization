import Papers.WP.Proof.Intersection.GeneralMarkedStringAll

/-!
# The genus-zero ψ-intersection formula

For a stable genus-zero tuple of nonnegative degrees summing to `n - 3`,
the numerical intersection number is `(n - 3)! / ∏ dᵢ!`. The proof uses
only the string equation, symmetry, the unstable/negative-degree conventions,
and the value on the three-pointed sphere. No geometric realization is assumed.
-/

noncomputable section
namespace WP

private lemma factorial_product_lower (d : List ℕ) (j : ℕ)
    (hj : j < d.length) (hpos : 0 < d[j]!) :
    (d[j]! : ℝ) * ((d.set j (d[j]! - 1)).map (fun k => (k.factorial : ℝ))).prod =
      (d.map (fun k => (k.factorial : ℝ))).prod := by
  have h1 := (List.set_perm_cons_eraseIdx hj (d[j]! - 1)).map
    (fun k => (k.factorial : ℝ))
  have h2 := (List.getElem_cons_eraseIdx_perm hj).map
    (fun k => (k.factorial : ℝ))
  have hf : (d[j]! : ℝ) * ((d[j]! - 1).factorial : ℝ) = (d[j]!.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (Nat.ne_of_gt hpos)
  rw [h1.prod_eq, ← h2.prod_eq]
  simp only [List.map_cons, List.prod_cons]
  rw [← mul_assoc, hf]
  simp [hj]

private lemma sum_entries_real (d : List ℕ) :
    (∑ j ∈ Finset.range d.length, (d[j]! : ℝ)) = (d.sum : ℝ) := by
  induction d with
  | nil => simp
  | cons a d ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getElem!_cons_zero,
      List.getElem!_cons_succ, List.sum_cons, Nat.cast_add]
    rw [ih]
    ring

private theorem pure_genus_zero_aux (P : PsiTheory) (n : ℕ) :
    ∀ d : List ℕ, d.length = n → 3 ≤ d.length → d.sum = d.length - 3 →
      pure P 0 d = ((d.length - 3).factorial : ℝ) /
        (d.map (fun k => (k.factorial : ℝ))).prod := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d he hn hdim
    by_cases hbase : d.length = 3
    · have hsum : d.sum = 0 := by omega
      have hz : d = List.replicate 3 0 := by
        have hz' : ∀ k ∈ d, k = 0 := by
          intro k hk
          have hle := List.single_le_sum (fun x hx => Nat.zero_le x) k hk
          omega
        have hrep : d = List.replicate d.length 0 := List.eq_replicate_iff.mpr ⟨rfl, hz'⟩
        simpa [hbase] using hrep
      rw [hz]
      norm_num [pure, P.base₀]
    · have hzero : (0 : ℕ) ∈ d := by
        by_contra hz
        have hlow := List.length_le_sum_of_one_le d (by
          intro k hk
          have : k ≠ 0 := fun h => hz (h ▸ hk)
          omega)
        omega
      let t := d.erase 0
      have hp : d.Perm (0 :: t) := List.perm_cons_erase hzero
      have hl : d.length = t.length + 1 := by simpa using hp.length_eq
      have htlen : 3 ≤ t.length := by omega
      have htsum : t.sum = t.length - 2 := by
        have hs := hp.sum_eq
        simp only [List.sum_cons, zero_add] at hs
        omega
      have hpsi : pure P 0 d = pure P 0 (0 :: t) := P.symmetry 0 _ _ (hp.map Int.ofNat)
      have hprod : (d.map (fun k => (k.factorial : ℝ))).prod =
          (t.map (fun k => (k.factorial : ℝ))).prod := by
        simpa using (hp.map (fun k => (k.factorial : ℝ))).prod_eq
      have hprod_ne : (t.map (fun k => (k.factorial : ℝ))).prod ≠ 0 := by
        apply List.prod_ne_zero
        intro hx
        obtain ⟨k, hk, h0⟩ := List.mem_map.mp hx
        exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) h0
      rw [hpsi, pure_external_string P 0 t (by unfold Stable; omega), hprod]
      calc
        (∑ j ∈ Finset.range t.length,
            if 0 < t[j]! then pure P 0 (t.set j (t[j]! - 1)) else 0) =
            ∑ j ∈ Finset.range t.length,
              (t[j]! : ℝ) * ((t.length - 3).factorial : ℝ) /
                (t.map (fun k => (k.factorial : ℝ))).prod := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_range.mp hj
          by_cases hpos : 0 < t[j]!
          · rw [ite_eq_left hpos]
            have hlow := lower_entry_sum t j hj' hpos
            rw [ih t.length (by omega) (t.set j (t[j]! - 1)) (by simp)
              (by simpa using htlen) (by simp only [List.length_set]; omega)]
            simp only [List.length_set]
            have hfac := factorial_product_lower t j hj' hpos
            have hfac_ne : ((t.set j (t[j]! - 1)).map
                (fun k => (k.factorial : ℝ))).prod ≠ 0 := by
              apply List.prod_ne_zero
              intro hx
              obtain ⟨k, hk, h0⟩ := List.mem_map.mp hx
              exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) h0
            apply (div_eq_div_iff hfac_ne hprod_ne).mpr
            rw [← hfac]
            ring
          · have hz : t[j]! = 0 := by omega
            simp [hz]
        _ = (t.sum : ℝ) * ((t.length - 3).factorial : ℝ) /
            (t.map (fun k => (k.factorial : ℝ))).prod := by
          rw [← Finset.sum_div, ← Finset.sum_mul, sum_entries_real]
        _ = ((d.length - 3).factorial : ℝ) /
            (t.map (fun k => (k.factorial : ℝ))).prod := by
          congr 1
          have heq : d.length - 3 = (t.length - 3) + 1 := by omega
          rw [heq, Nat.factorial_succ, Nat.cast_mul, htsum]
          congr 1
          congr 1
          omega

/-- The complete genus-zero formula, in the original pure-intersection normalization. -/
theorem pure_genus_zero (P : PsiTheory) (d : List ℕ)
    (hn : 3 ≤ d.length) (hdim : d.sum = d.length - 3) :
    pure P 0 d = ((d.length - 3).factorial : ℝ) /
      (d.map (fun k => (k.factorial : ℝ))).prod :=
  pure_genus_zero_aux P d.length d rfl hn hdim

/-- In Eq. 4.3 the genus-zero factorial cancels against the exact integer Gamma
factor. This supplies the full stable genus-zero range of the paper's normalized
pure numbers, rather than only individual low-point values. -/
theorem pureC_genus_zero (P : PsiTheory) (d : List ℕ)
    (hn : 3 ≤ d.length) (hdim : d.sum = d.length - 3) :
    pureC P 0 d = (d.map (fun k => (oddFactorial k : ℝ))).prod /
      ((3 : ℝ) ^ (d.length - 2) * (d.map (fun k => (k.factorial : ℝ))).prod) := by
  have hc : complexity 0 d.length = (d.length - 3) + 1 := by
    unfold complexity
    omega
  have hf : ((d.length - 3).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (d.length - 3)
  have hpow : complexity 0 d.length = d.length - 2 := by simp [complexity]
  unfold pureC
  rw [pure_genus_zero P d hn hdim]
  simp only [pow_zero, one_mul]
  rw [hc, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  rw [← hc, hpow]
  field_simp

end WP
