import Papers.WP.Proof.Spectral.Huang.Polynomial.OrbitalLinear

noncomputable section
namespace WP.V5.Spectral.DirectLimitIdentification
universe u v w
open WP WP.External Finset
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  {f : ℝ → ℝ} {T B : ℝ}

include A

theorem short_expectation_eq_simple {g n : ℕ} (hg : 3 ≤ g)
    (hf : HuangTest f T B) (hT : T < Real.pi / 2) :
    huangOrbitalExpectation G H g n f T = huangSimpleIntegral G g n f := by
  have hg' : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hsize : T < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2) := by
    have h : (1 / 2 : ℝ) ≤ (g : ℝ) - 1 + (n : ℝ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  rw [A.exact_orbital_formula g n hg f T B hf hsize, add_eq_left]
  apply sum_eq_zero
  intro q _
  have hm : ⌊2 * T / Real.pi⌋₊ < 1 :=
    (Nat.floor_lt (div_nonneg (mul_nonneg (by norm_num) hf.1) Real.pi_pos.le)).mpr
      ((div_lt_iff₀ Real.pi_pos).mpr (by push_cast; linarith))
  have hs := q.property.2.1
  have he := q.property.2.2
  unfold Stable at hs
  unfold carrierComplexity at he
  omega

end WP.V5.Spectral.DirectLimitIdentification
end

/-! Separation at unit length before applying the exact orbital formula.
The short test lies strictly below the first Euler threshold. -/
noncomputable section
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External CriticalCountProof DirectLimitIdentification Finset MeasureTheory

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
  {f : ℝ → ℝ} {T B : ℝ} {g n : ℕ}

/-- The part of a test applied to lengths at most one. -/
def shortPart (f : ℝ → ℝ) (x : ℝ) : ℝ := if |x| ≤ 1 then f x else 0

/-- The test on lengths above one, including repetitions of shorter curves. -/
def longPart (f : ℝ → ℝ) (x : ℝ) : ℝ := if |x| ≤ 1 then 0 else f x

theorem shortPart_add_longPart (f : ℝ → ℝ) : shortPart f + longPart f = f := by
  ext x
  simp only [Pi.add_apply, shortPart, longPart]
  split <;> simp

theorem shortPart_test (hf : HuangTest f T B) : HuangTest (shortPart f) 1 B := by
  refine ⟨zero_le_one, hf.2.1, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
      hf.2.2.1 measurable_const
  · intro x
    simp only [shortPart, abs_neg, hf.2.2.2.1 x]
  · intro x
    unfold shortPart
    split
    · exact hf.2.2.2.2.1 x
    · simpa only [abs_zero] using hf.2.1
  · intro x hx
    exact ite_eq_right hx.not_ge

theorem longPart_test (hf : HuangTest f T B) : HuangTest (longPart f) T B := by
  refine ⟨hf.1, hf.2.1, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
      measurable_const hf.2.2.1
  · intro x
    simp only [longPart, abs_neg, hf.2.2.2.1 x]
  · intro x
    unfold longPart
    split
    · simpa only [abs_zero] using hf.2.1
    · exact hf.2.2.2.2.1 x
  · intro x hx
    simp only [longPart, hf.2.2.2.2.2 x hx, ite_self]

include A in
theorem split_orbital_expectation (hg : 3 ≤ g) (hf : HuangTest f T B) :
    huangOrbitalExpectation G H g n f T = huangSimpleIntegral G g n (shortPart f) +
      huangOrbitalExpectation G H g n (longPart f) T := by
  have h₁ := shortPart_test hf
  have h₂ := longPart_test hf
  have h₃ : HuangTest (shortPart f) T B := by
    refine ⟨hf.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, h₁.2.2.2.2.1, ?_⟩
    intro x hx
    simp only [shortPart, hf.2.2.2.2.2 x hx, ite_self]
  rw [← short_expectation_eq_simple G H A hg h₁ (by linarith [Real.pi_gt_three]),
    orbital_expectation_cutoff_independent G H g n (shortPart f) 1 T h₁.2.2.2.2.2 h₃.2.2.2.2.2]
  conv_lhs => rw [← shortPart_add_longPart f]
  unfold huangOrbitalExpectation
  simp_rw [primitive_orbital_add]
  exact integral_add (A.orbital_integrable g n hg _ _ _ h₃)
    (A.orbital_integrable g n hg _ _ _ h₂)

/-- The exact signed expectation can use only tests above unit length on the
intrinsic carrier fibres. This holds for every admissible support radius. -/
theorem integrated_carrier_split (hg : 3 ≤ g) (hf : HuangTest f T B)
    (hT : T < Real.pi * ((g : ℝ) - 1 + (n : ℝ) / 2)) :
    huangOrbitalExpectation G H g n f T =
      huangSimpleIntegral G g n (shortPart f) + huangSimpleIntegral G g n (longPart f) +
      ∑ q : HuangCarrierTypes T, huangCarrierIntegral G A.bordered g n
        q.val.1 q.val.2.1 q.val.2.2 q.property.2.1 (longPart f) T := by
  rw [split_orbital_expectation G H A hg hf,
    A.exact_orbital_formula g n hg _ T B (longPart_test hf) hT, add_assoc]

end WP.V5.Spectral.RecordsProof
