import Papers.WP.Proof.Marked.SharpProfileLargeWeight
import Papers.WP.Proof.Marked.LinearProfileFirstOrder

/-! The exact normalization needed for the strict sharp-profile induction.
The large-weight step keeps the original geometric constant. -/

noncomputable section
namespace WP.HigherOrder
open Set Finset

private theorem sum_geometric_le_sub (x : ℝ) (hx : 2 ≤ x) (n : ℕ) :
    ∑ i ∈ range n, x^i ≤ x^n-1 := by
  have hx0 : 0 ≤ x := by linarith
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    have he := mul_le_mul_of_nonneg_left hx (pow_nonneg hx0 n)
    linarith only [ih,he]

/-- Above the geometric window the actual profile norm controls the full
remainder, with the same constant used in its coefficient estimates. -/
theorem actual_sharp_profile_large_weight_geometric (P : PsiTheory)
    (M A B : ℝ) (hM : 0 ≤ M) (hA : 1 ≤ A) (hB : 0 ≤ B) (g L : ℕ)
    (d : List ℕ) (hd : 1 ≤ d.length) (hs : Stable g d.length) (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (hCoeff : ∀ j < L, |PowerSeries.coeff j (formalProfile P Y d)| ≤
      A*(B*sharpProfileOrderWeight M j d)^j)
    (hLarge : 2 ≤ B*sharpProfileOrderWeight M L d/(complexity g d.length:ℝ)) :
    |profile P g d Y-truncationValue (formalProfile P Y d) L (1/(complexity g d.length:ℝ))| ≤
      A*(B*sharpProfileOrderWeight M L d/(complexity g d.length:ℝ))^L := by
  let h : ℝ := complexity g d.length
  let x := B*sharpProfileOrderWeight M L d/h
  have hh : 0 < h := by
    unfold h
    exact_mod_cast (show 0 < complexity g d.length by unfold Stable complexity at *; omega)
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨h0,h1⟩ := normalized_profile_bounds P g d hs hd Y hY
  have h0' : 0 ≤ profile P g d Y := h0
  have hp : |profile P g d Y| ≤ 1 := (abs_of_nonneg h0').trans_le h1
  have ht (j : ℕ) (hj : j ∈ range L) : |PowerSeries.coeff j (formalProfile P Y d)/h^j| ≤ A*x^j := by
    have hj' := mem_range.mp hj
    rw [abs_div,abs_of_pos (pow_pos hh _)]
    have hc := hCoeff j hj'
    have he := mul_le_mul_of_nonneg_left (sharpProfileOrderWeight_mono hM d hj'.le) hB
    have hpow := pow_le_pow_left₀ (mul_nonneg hB (sharpProfileOrderWeight_nonneg hM _ _)) he j
    calc
      _ ≤ (A*(B*sharpProfileOrderWeight M L d)^j)/h^j :=
        div_le_div_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hpow hA0))
          (pow_nonneg hh.le _)
      _ = _ := by unfold x; rw [div_pow]; ring
  rw [truncationValue_at_inverse]
  change |profile P g d Y-∑ j ∈ range L,PowerSeries.coeff j (formalProfile P Y d)/h^j| ≤ A*x^L
  calc
    _ ≤ |profile P g d Y|+|∑ j ∈ range L,PowerSeries.coeff j (formalProfile P Y d)/h^j| :=
      abs_sub _ _
    _ ≤ 1+∑ j ∈ range L, A*x^j := add_le_add hp
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ht))
    _ = 1+A*∑ j ∈ range L,x^j := by rw [mul_sum]
    _ ≤ 1+A*(x^L-1) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sum_geometric_le_sub x hLarge L) hA0)
    _ ≤ _ := by linarith only [hA]

/-- The original actual first-order bound supplies the base case in the
mixed marking and degree norm on the linear marking window. -/
theorem sharp_profile_actual_first_order (P : PsiTheory) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ M : ℝ, 1 ≤ M → ∀ g : ℕ, ∀ d : List ℕ,
      1 ≤ d.length → Stable g d.length → (d.length:ℝ) ≤ η*(complexity g d.length:ℝ) →
      ∀ Y ∈ Icc 0 y₀,
        |profile P g d Y-truncationValue (formalProfile P Y d) 1 (1/(complexity g d.length:ℝ))| ≤
          C*sharpProfileOrderWeight M 1 d/(complexity g d.length:ℝ) := by
  obtain ⟨η,C,hη,_hη1,hC,hFirst⟩ := profile_linear_markings_first_order P
  refine ⟨η,C,hη,hC,?_⟩
  intro M hM g d hd hs hWin Y hY
  let p : ℝ := d.length
  let D : ℝ := d.sum
  let X := D+M
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hX : 1 ≤ X := by unfold X; linarith
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hK : 1 ≤ p+M := by linarith
  have hDX : D ≤ X := by unfold X; linarith
  have hCross : D+p+1 ≤ (p+M)*X := by
    have hv := mul_le_mul_of_nonneg_right hK hD
    have he := mul_le_mul_of_nonneg_left hM (zero_le_one.trans hK)
    unfold X
    nlinarith only [hv,he,hM]
  have hMajor : D*(D+p+1) ≤ sharpProfileOrderWeight M 1 d := by
    have he := mul_le_mul hDX hCross (by positivity) hX₀
    simpa only [mul_left_comm, ← pow_two, X, p,D,sharpProfileOrderWeight,Nat.cast_one,mul_one] using he
  have he := hFirst g d.length hd hs hWin Y hY d rfl
  rw [truncationValue_at_inverse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,formalProfile,PowerSeries.coeff_mk,
    profileCoefficient_zero,pow_zero,div_one,zero_add]
  rw [abs_sub_comm,abs_of_nonneg he.1]
  exact (he.2.trans (min_le_right _ _)).trans (div_le_div_of_nonneg_right
    (by simpa only [p,D,mul_assoc] using mul_le_mul_of_nonneg_left hMajor hC.le) (Nat.cast_nonneg _))

end WP.HigherOrder
