import Papers.WP.Proof.HigherOrder.V5UncorrectedGaussianFirstIdentity
import Papers.WP.Proof.HigherOrder.V5ActualCanonicalG1
import Papers.WP.Proof.HigherOrder.V5MarkedCoefficientExtension
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Repr2 Set Filter Asymptotics
open scoped Topology

lemma actual_first_coefficient_difference_uniform (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y∈Icc (0:ℝ) y₀,
      |extractedCoefficient P p 1 Y-markedCoefficient P p 1 Y| ≤ C := by
  obtain ⟨C,B,-,-,hC,hB,-,-,hExt,-,-,-⟩ := actual_canonical_expansion P p hp
  obtain ⟨Ω,F,-,hcover,-,htrace,hbound⟩ := hExt
  obtain ⟨Cm,Bm,hCm,hBm,Ωm,ac,L,-,hcoverm,-,htracem,hboundm⟩ :=
    markedCoefficient_common_complex_gevrey_one P p hp
  refine ⟨C*B+Cm*Bm,by positivity,?_⟩
  intro Y hY
  have hf := hbound 1 Y (hcover Y hY)
  rw [htrace 1 Y hY] at hf
  norm_num only [Complex.norm_real,Real.norm_eq_abs,pow_one,Nat.factorial_one,Nat.cast_one,mul_one] at hf
  have hm := hboundm 1 Y (hcoverm Y hY)
  rw [(htracem 1 Y hY).2] at hm
  have hL : |markedCoefficient P p 1 Y| ≤ Cm*Bm := by
    have hh := (le_add_of_nonneg_left (norm_nonneg (ac 1 Y))).trans hm
    simpa only [Complex.norm_real,Real.norm_eq_abs,pow_one,Nat.factorial_one,Nat.cast_one,mul_one] using hh
  exact (abs_sub _ _).trans (add_le_add hf hL)

lemma uncorrected_first_quotient_uniform (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x∈Ioo (0:ℝ) xCritical,
      |uncorrectedPoissonQuotient p 1 x| ≤ C := by
  obtain ⟨C,hC,hbound⟩ := actual_first_coefficient_difference_uniform P p hp
  refine ⟨C,hC,?_⟩
  intro x hx
  obtain ⟨hY,hXY⟩ := inverseY_branch x ⟨hx.1.le,hx.2⟩
  have hYpos : 0 < inverseY x := by
    by_contra h
    have he : inverseY x=0 := by linarith [hY.1]
    rw [he,XR_zero] at hXY
    linarith [hx.1]
  have hi := uncorrected_first_quotient_actual_coefficients P p (inverseY x)
  rw [hXY] at hi
  have hr : extractedCoefficient P p 1 (inverseY x)=rawExtractedCoefficient P p 1 (inverseY x) := by
    rw [extractedCoefficient,ite_eq_right hYpos.ne',ite_eq_right hY.2.ne]
  rw [hi,←hr]
  exact hbound _ ⟨hY.1,hY.2.le⟩

lemma uncorrected_first_principal_pole (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    (fun x:ℝ => gaussianModelCoefficient p 1 x-
      PowerSeries.coeff 1 poissonStirlingSeries*Real.rpow (Psi x) (-(1:ℝ)))
      =O[𝓝[>] (0:ℝ)] (fun x => Real.rpow (Psi x) (1-(1:ℝ))) := by
  obtain ⟨C,-,hbound⟩ := uncorrected_first_quotient_uniform P p hp
  apply IsBigO.of_bound C
  filter_upwards [(eventually_lt_nhds WP.Analysis.xCritical_pos_parameter).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hxl hxp
  have he : gaussianModelCoefficient p 1 x-
      PowerSeries.coeff 1 poissonStirlingSeries*Real.rpow (Psi x) (-(1:ℝ))=
        uncorrectedPoissonQuotient p 1 x := by
    have hpow : Real.rpow (Psi x) (-1:ℝ)=(Psi x)⁻¹ := Real.rpow_neg_one _
    rw [uncorrected_poisson_quotient_first,poissonStirlingSeries_one,hpow]
    ring
  have hzero : Real.rpow (Psi x) (1-(1:ℝ))=1 := by
    norm_num only [sub_self]
    exact Real.rpow_zero _
  simpa only [he,hzero,Real.norm_eq_abs,abs_one,mul_one] using hbound x ⟨hxp,hxl⟩
end WP.HigherOrder.V5
