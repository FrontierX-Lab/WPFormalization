import Papers.WP.Proof.Spectral.Huang.RecordSource.RepetitionTermSharp
import Papers.WP.Proof.Spectral.Huang.RecordSource.SupportedLinearIntegral

noncomputable section
namespace WP.V5.Spectral.RecordsProof
open WP.V5.Spectral.RetainedProof MeasureTheory Set Real

/-- The literal Dirichlet series defining zeta(3), with the same positive
integer repetition indexing as the orbital integral. -/
def zetaThree : ℝ := ∑'j:ℕ,1/(((j+1:ℕ):ℝ)^3)

lemma zeta_three_summable : Summable (fun j:ℕ=>1/(((j+1:ℕ):ℝ)^3)) :=
  (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by norm_num : 1<3))

lemma repetition_term_integral_norm (f W : ℝ → ℝ) (T B M : ℝ) (d : ℕ)
    (hf : HuangTest f T B) (hM : 0≤M) (hW : Measurable W)
    (hbound : ∀x:ℝ,0<x → |W x|≤M*(1+x)^d*exp x) (j : ℕ) :
    IntegrableOn (repetitionTerm f W j) (Ioi 0) volume ∧
      (∫x in Ioi 0,|repetitionTerm f W j x|)≤
        (M*(1+T)^d*exp T*B*T^2/2)/(((j+1:ℕ):ℝ)^3) := by
  have hT : 0≤T := hf.1
  have hB : 0≤B := hf.2.1
  have hν : (0:ℝ)<((j+1:ℕ):ℝ) := by positivity
  obtain ⟨hi,hb⟩ := supported_linear_integral (repetitionTerm f W j) (T/((j+1:ℕ):ℝ))
    (M*(1+T)^d*exp T*B/((j+1:ℕ):ℝ)) (by positivity) (by positivity)
    (repetition_term_measurable f W T B hf hW j)
    (repetition_term_zero_above f W T B hf j)
    (repetition_term_sharp_pointwise f W T B M d hf hM hbound j)
  refine ⟨hi,hb.trans_eq ?_⟩
  field_simp

/-- Exact source (3.19) norm with zeta(3)/2 and T^2, including T=0.
The stronger constant is proved from each literal term and summed here;
this theorem imports no classical repetition input. -/
theorem sharp_repetition_bound (f W : ℝ → ℝ) (T B M : ℝ) (d : ℕ)
    (hf : HuangTest f T B) (hM : 0≤M) (hW : Measurable W)
    (hbound : ∀x:ℝ,0<x → |W x|≤M*(1+x)^d*exp x) :
    |repetitionIntegral f W|≤zetaThree/2*M*T^2*(1+T)^d*exp T*B := by
  have hT : 0≤T := hf.1
  have hB : 0≤B := hf.2.1
  have hi (j:ℕ) := repetition_term_integral_norm f W T B M d hf hM hW hbound j
  let C : ℝ := M*(1+T)^d*exp T*B*T^2/2
  have hC : 0≤C := by dsimp [C];positivity
  have hmajor : Summable (fun j:ℕ=>C/(((j+1:ℕ):ℝ)^3)) := by
    simpa only [div_eq_mul_inv,one_mul] using zeta_three_summable.mul_left C
  have hnorm : Summable (fun j:ℕ=>∫x in Ioi 0,‖repetitionTerm f W j x‖) :=
    Summable.of_nonneg_of_le (fun j=>integral_nonneg fun x=>norm_nonneg _) (fun j=>by
      simpa only [Real.norm_eq_abs] using (hi j).2) hmajor
  have hnormInt : Summable (fun j:ℕ=>‖∫x in Ioi 0,repetitionTerm f W j x‖) :=
    hnorm.of_nonneg_of_le (fun j=>norm_nonneg _) (fun j=>norm_integral_le_integral_norm _)
  have heq := integral_tsum_of_summable_integral_norm (fun j=>(hi j).1) hnorm
  change |∫x in Ioi 0,∑'j:ℕ,repetitionTerm f W j x|≤_
  rw [←heq]
  have hb := (norm_tsum_le_tsum_norm hnormInt).trans
    (hnormInt.tsum_le_tsum (fun j=>(norm_integral_le_integral_norm _).trans (by
      simpa only [Real.norm_eq_abs] using (hi j).2)) hmajor)
  have hsum : (∑'j:ℕ,C/(((j+1:ℕ):ℝ)^3))=C*zetaThree := by
    simp only [div_eq_mul_inv,zetaThree,one_mul,tsum_mul_left]
  rw [hsum] at hb
  simpa only [Real.norm_eq_abs] using hb.trans_eq (by dsimp [C];ring)
end WP.V5.Spectral.RecordsProof
