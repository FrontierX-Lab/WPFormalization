import Papers.WP.Proof.HigherOrder.V5UnmarkedShiftCancellation

/-! The original formal cusp series, regraded to the child's complexity,
is exactly the original unshifted weighted profile sum. Both actual and finite
formal sums have genuine HasSum statements, including all invalid degrees. -/
noncomputable section
open Set PowerSeries
namespace WP.HigherOrder.V5
lemma complexityShift_C_mul (c a : ℝ) (f : Series) :
    complexityShift c (C a*f) = C a*complexityShift c f := by
  unfold complexityShift
  rw [PowerSeries.subst_mul
    (PowerSeries.HasSubst.of_constantCoeff_zero' (shiftVariable_constant c)),PowerSeries.subst_C]
  rfl

lemma shifted_formal_cusp_eq_child_sum (P : PsiTheory) (p : ℕ) (Y : ℝ)
    (hY : Y ∈ Icc (0:ℝ) y₀) :
    complexityShift 1 (formalCusp P Y p) =
      C (A Y)⁻¹ * coefficientSum (fun l : ℕ =>
        C (bCoeff Y (l+1))*formalProfile P Y ((l+1)::List.replicate p 0)) := by
  rw [formalCusp_recursion P Y hY p,cuspSeries,complexityShift_C_mul]
  rw [complexityShift_coefficientSum 1 _ (by
    intro i
    simpa only [PowerSeries.coeff_C_mul] using shifted_head_coeff_summable P p i Y hY)]
  congr 1
  congr 1
  funext l
  rw [complexityShift_C_mul,complexityShift_one_neg_one]

lemma child_head_coeff_summable (P : PsiTheory) (p i : ℕ) (Y : ℝ)
    (hY : Y ∈ Icc (0:ℝ) y₀) :
    Summable (fun l : ℕ => bCoeff Y (l+1)*
      PowerSeries.coeff i (formalProfile P Y ((l+1)::List.replicate p 0))) := by
  let w : ℕ → ℝ := fun j => PowerSeries.coeff (i-j)
    (((1-C (1:ℝ)*PowerSeries.X : Series)⁻¹)^j)
  have hs : ∀ j ∈ Finset.range (i+1), Summable (fun l : ℕ =>
      bCoeff Y (l+1)*PowerSeries.coeff j
        (complexityShift (-1) (formalProfile P Y ((l+1)::List.replicate p 0)))*w j) :=
    fun j hj => (shifted_head_coeff_summable P p j Y hY).mul_right _
  apply (summable_sum (s := Finset.range (i+1)) hs).congr
  intro l
  have he : PowerSeries.coeff i (formalProfile P Y ((l+1)::List.replicate p 0)) =
      ∑ j ∈ Finset.range (i+1), PowerSeries.coeff j
        (complexityShift (-1) (formalProfile P Y ((l+1)::List.replicate p 0)))*w j := by
    calc
      _ = PowerSeries.coeff i (complexityShift 1
          (complexityShift (-1) (formalProfile P Y ((l+1)::List.replicate p 0)))) :=
        congrArg (PowerSeries.coeff i)
          (complexityShift_one_neg_one (formalProfile P Y ((l+1)::List.replicate p 0))).symm
      _ = _ := complexityShift_coeff_sum 1
        (complexityShift (-1) (formalProfile P Y ((l+1)::List.replicate p 0))) i
  rw [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma child_formal_cusp_truncation_hasSum (P : PsiTheory) (p L : ℕ) (Y t : ℝ)
    (hY : Y ∈ Icc (0:ℝ) y₀) :
    HasSum (fun l : ℕ => (A Y)⁻¹*bCoeff Y (l+1)*
      truncationValue (formalProfile P Y ((l+1)::List.replicate p 0)) L t)
      (truncationValue (complexityShift 1 (formalCusp P Y p)) L t) := by
  have hcoeff (j : ℕ) : PowerSeries.coeff j (complexityShift 1 (formalCusp P Y p)) =
      (A Y)⁻¹ * (∑' l : ℕ, bCoeff Y (l+1)*
        PowerSeries.coeff j (formalProfile P Y ((l+1)::List.replicate p 0))) := by
    rw [shifted_formal_cusp_eq_child_sum P p Y hY]
    simp only [PowerSeries.coeff_C_mul,coefficientSum_coeff]
  have hsumj (j : ℕ) : HasSum (fun l : ℕ => ((A Y)⁻¹*bCoeff Y (l+1)*
      PowerSeries.coeff j (formalProfile P Y ((l+1)::List.replicate p 0)))*t^j)
      (PowerSeries.coeff j (complexityShift 1 (formalCusp P Y p))*t^j) := by
    have hh := ((child_head_coeff_summable P p j Y hY).hasSum.mul_left (A Y)⁻¹).mul_right (t^j)
    rw [←hcoeff] at hh
    convert hh using 1
    funext l
    ring
  have hsum := hasSum_sum (s := Finset.range L) (fun j hj => hsumj j)
  convert hsum using 1
  · funext l
    simp only [truncationValue,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  · rfl

lemma child_actual_cusp_remainder_hasSum (P : PsiTheory) (g p L : ℕ) (hs : Stable g p)
    (Y t : ℝ) (hY : Y ∈ Icc (0:ℝ) y₀) :
    HasSum (fun l : ℕ => (A Y)⁻¹*bCoeff Y (l+1)*
      (profile P g ((l+1)::List.replicate p 0) Y-
        truncationValue (formalProfile P Y ((l+1)::List.replicate p 0)) L t))
      (cuspCorrection P g p Y-truncationValue (complexityShift 1 (formalCusp P Y p)) L t) := by
  have hh := (actual_cusp_hasSum P g p hs Y hY).sub
    (child_formal_cusp_truncation_hasSum P p L Y t hY)
  convert hh using 1
  funext l
  ring
end WP.HigherOrder.V5
