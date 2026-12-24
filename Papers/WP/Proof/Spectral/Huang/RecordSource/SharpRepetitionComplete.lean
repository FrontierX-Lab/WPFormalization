import Papers.WP.Proof.Spectral.Huang.RecordSource.RepetitionIntegralSharp

noncomputable section
namespace WP.V5.Spectral.RecordsProof
open WP.V5.Spectral.RetainedProof MeasureTheory Set Real
open scoped ENNReal

/-- Sum the literal single-term integrals in L¹ and retain the sharp
source constant. -/
theorem sharp_repetition_integral (f W : ℝ → ℝ) (T B M : ℝ) (d : ℕ)
    (hf : HuangTest f T B) (hM : 0≤M) (hW : Measurable W)
    (hbound : ∀x:ℝ,0<x → |W x|≤M*(1+x)^d*exp x) :
    IntegrableOn (repetitionSeries f W) (Ioi 0) volume ∧
      |repetitionIntegral f W|≤zetaThree/2*M*T^2*(1+T)^d*exp T*B := by
  refine ⟨?_, sharp_repetition_bound f W T B M d hf hM hW hbound⟩
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F := repetitionTerm f W
  let C := M * (1 + T)^d * exp T * B * T^2 / 2
  have hM₀ (j : ℕ) : Measurable (F j) :=
    repetition_term_measurable f W T B hf hW j
  have hTerm (j : ℕ) := repetition_term_integral_norm f W T B M d hf hM hW hbound j
  have hsumMajor : Summable (fun j : ℕ => C / (((j + 1 : ℕ) : ℝ)^3)) := by
    simpa only [div_eq_mul_inv, one_mul] using zeta_three_summable.mul_left C
  have hnorm : Summable (fun j : ℕ => ∫ x, ‖F j x‖ ∂μ) :=
    Summable.of_nonneg_of_le
      (fun j => integral_nonneg (fun x => norm_nonneg (F j x)))
      (fun j => by simpa only [F, C, μ, Real.norm_eq_abs] using (hTerm j).2)
      hsumMajor
  have hEach (j : ℕ) : (∫⁻ x, ‖F j x‖ₑ ∂μ) = ‖∫ x, ‖F j x‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hTerm j).1.norm, ENNReal.coe_nnreal_eq]
    have hI : 0 ≤ ∫ x, |F j x| ∂μ := integral_nonneg (fun x => abs_nonneg (F j x))
    simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hI]
  refine ⟨(Measurable.tsum hM₀).aestronglyMeasurable, ?_⟩
  change (∫⁻ x, ‖∑' j, F j x‖ₑ ∂μ) < ⊤
  refine (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)).trans_lt ?_
  rw [lintegral_tsum (fun j => (hM₀ j).enorm.aemeasurable)]
  simp only [hEach]
  exact (tsum_enorm_ne_top_iff_summable_norm.mpr hnorm.norm).lt_top

/-- Ordinary uniform norm of a globally bounded real test, independent of its
chosen bound B. Boundedness is proved below before csSup is used. -/
def sourceSupNorm (f : ℝ → ℝ) : ℝ := sSup (Set.range fun x=>|f x|)

lemma huang_test_source_norm (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    HuangTest f T (sourceSupNorm f) := by
  have hbounded : BddAbove (Set.range fun x=>|f x|) := by
    refine ⟨B,?_⟩
    rintro a ⟨x,rfl⟩
    exact hf.2.2.2.2.1 x
  have hpoint (x : ℝ) : |f x| ≤ sourceSupNorm f := le_csSup hbounded ⟨x,rfl⟩
  exact ⟨hf.1,(abs_nonneg (f 0)).trans (hpoint 0),hf.2.2.1,hf.2.2.2.1,hpoint,hf.2.2.2.2.2⟩

/-- Literal source norm statement with ||H||_infinity, rather than an
unspecified upper bound. No continuity or positivity of the signed test is
added; the Borel kernel is the usual integrability context. -/
theorem source_repetition_bound (f W : ℝ → ℝ) (T B M : ℝ) (d : ℕ)
    (hf : HuangTest f T B) (hM : 0≤M) (hW : Measurable W)
    (hbound : ∀x:ℝ,0<x → |W x|≤M*(1+x)^d*exp x) :
    |repetitionIntegral f W|≤zetaThree/2*M*T^2*(1+T)^d*exp T*(sourceSupNorm f) :=
  sharp_repetition_bound f W T (sourceSupNorm f) M d (huang_test_source_norm f T B hf) hM hW hbound
end WP.V5.Spectral.RecordsProof
