import Papers.WP.Proof.HigherOrder.V5CanonicalCoefficientBounds
import Papers.WP.Proof.HigherOrder.V5ComplexGevreyOneAlgebra
import Papers.WP.Proof.HigherOrder.V5ExtractionOrderControl
import Papers.WP.Proof.HigherOrder.TransportCoefficientComplex

/-! The actual canonical cusp inverse has a common holomorphic G1 bound.
The new C1 coefficient theorem supplies the true single-order weight, and
ordinary complex unit inversion preserves a single factorial. -/
noncomputable section
open Set PowerSeries
namespace WP.HigherOrder.V5
lemma common_complex_cusp_inverse_gevrey_one (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω : Set ℂ) (R : ℂ → ℂ) (Ci Bi : ℝ),
      IsOpen Ω ∧ Convex ℝ Ω ∧ (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω) ∧ 0 < Ci ∧ 0 < Bi ∧
      AnalyticOnNhd ℂ R Ω ∧ (∀ z ∈ Ω, WP.Analysis.complexAUnit z ≠ 0) ∧
      (∀ Y ∈ Ico (0:ℝ) y₀, R (Y:ℂ) = (r Y:ℂ)) ∧ R y₀ = 0 ∧ deriv R y₀ = -3 ∧
      AnalyticOnNhd ℂ (ComplexCanonical.kernelA R) Ω ∧
      (∀ z ∈ Ω, ComplexCanonical.kernelA R z ≠ 0) ∧
      (∀ n, AnalyticOnNhd ℂ (fun z => ComplexCanonical.cuspCoefficient P R z p n) Ω) ∧
      ∀ n z, z ∈ Ω → ‖PowerSeries.coeff n ((ComplexCanonical.formalCusp P R z p)⁻¹)‖ ≤
        Ci*Bi^n*(n.factorial:ℝ) := by
  obtain ⟨Ω,R,ρ,K,A₀,hΩ,hΩv,hcover,hρ,hK,hA₀,hR,hunit,hraw,hR0,hR',hA,hAb,hcoef,hbound,
    hcrit,hmom,hsmallA,hsmallB,hphysical⟩ := ComplexCanonical.common_complex_canonical_inputs
  obtain ⟨T,hT,hsmall⟩ := hsmallB P
  let σ : ℝ := Real.log ρ/2
  have hσ : 0 < σ := half_pos (Real.log_pos hρ)
  have hgap : σ < Real.log ρ := half_lt_self (Real.log_pos hρ)
  obtain ⟨C,B,M,hC,hB,hM,hprofile,hscalar⟩ := canonical_coefficients_gevrey_one_on Ω P R ρ K A₀ T σ
    hρ hK hA₀ hT hσ hgap (fun z hz l => (hbound z hz l).2.1)
    (fun z hz l => (hbound z hz l).2.2) (fun z hz => (hAb z hz).2) hsmall
  have hhol := canonical_holomorphy_from_actual_inputs Ω hΩ P R ρ K A₀ T hρ hK hA₀ hT
    (fun l => (hcoef l).2.1) (fun l => (hcoef l).2.2.1)
    (fun z hz l => (hbound z hz l).2.1) (fun z hz l => (hbound z hz l).2.2)
    hA hAb (fun v d => (hsmallA P v d).1) hsmall
  let D : ℝ := B*(((p:ℝ)+M)*Real.exp 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hweight (n : ℕ) : ((p:ℝ)+M*n)^n ≤ (((p:ℝ)+M)*Real.exp 1)^n*(n.factorial:ℝ) := by
    cases n with
    | zero => simp
    | succ n => exact Analysis.V5.fixed_marking_order_factorial_bound p M (Nat.cast_nonneg _) hM.le _ (by omega)
  have hcusp (n : ℕ) (z : ℂ) (hz : z ∈ Ω) :
      ‖PowerSeries.coeff n (ComplexCanonical.formalCusp P R z p)‖ ≤ C*D^n*(n.factorial:ℝ) := by
    have he := (le_add_of_nonneg_right (norm_nonneg (ComplexCanonical.genusCoefficient P R z p n))).trans
      (hscalar n p hp z hz)
    have he' : ‖PowerSeries.coeff n (ComplexCanonical.formalCusp P R z p)‖ ≤
        C*B^n*((p:ℝ)+M*n)^n := by
      simpa only [ComplexCanonical.formalCusp,PowerSeries.coeff_mk] using he
    apply he'.trans
    have hm := mul_le_mul_of_nonneg_left (hweight n) (by positivity : 0 ≤ C*B^n)
    convert hm using 1
    dsimp [D]
    rw [mul_pow]
    ring
  refine ⟨Ω,R,2,8*(C+1)*D*Real.exp 1,hΩ,hΩv,hcover,by norm_num,by positivity,hR,
    (fun z hz => (hunit z hz).1),hraw,hR0,hR',hA,(fun z hz => (hAb z hz).1),
    (fun n => (hhol n).2.1 p),?_⟩
  intro n z hz
  exact Analysis.V5.complex_unit_inverse_gevrey_one_coeff_bound
    (ComplexCanonical.formalCusp P R z p) C D hC.le hD
    (ComplexCanonical.formalCusp_constant P R z p) (fun i => hcusp i z hz) n
end WP.HigherOrder.V5
