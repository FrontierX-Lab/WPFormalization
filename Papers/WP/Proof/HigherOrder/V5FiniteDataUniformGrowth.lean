import Papers.WP.Proof.Analysis.FiniteKernelDataComplex
import Papers.WP.Proof.HigherOrder.FiniteDataEnvironment
import Mathlib.Topology.Algebra.MvPolynomial
noncomputable section
namespace WP.HigherOrder.V5.StrictFiniteData
open Set WP.Analysis WP.HigherOrder.KernelFiniteData

lemma extension_continuousOn {Ω : Set ℂ} {f : ℝ → ℝ}
    (hcover : ∀ Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω)
    (hf : HasPhysicalHolomorphicExtension Ω f) : ContinuousOn f (Icc 0 y₀) := by
  obtain ⟨F,hF,he⟩ := hf
  have hc : ContinuousOn (fun Y:ℝ => (F (Y:ℂ)).re) (Icc 0 y₀) :=
    Complex.continuous_re.comp_continuousOn
      (hF.continuousOn.comp Complex.continuous_ofReal.continuousOn hcover)
  apply hc.congr
  intro Y hY
  change f Y=(F (Y:ℂ)).re
  rw [he Y hY]
  rfl

lemma finite_data_continuousOn (J N : ℕ) (i : Index J N) :
    ContinuousOn (fun Y => value J N Y i) (Icc (0:ℝ) y₀) := by
  obtain ⟨Ω,-,-,hcover,hA,hAi,hm,hc,-⟩ := common_holomorphic_finite_kernel_inputs
  apply extension_continuousOn hcover
  cases i with
  | area => exact hA
  | inverseArea => exact hAi
  | weightMoment k => exact (hm k.val).1
  | dilatonMoment k => exact (hm k.val).2
  | weightCoefficient l => exact (hc l.val).1
  | dilatonCoefficient l =>
    simpa only [value,bCoeff_eq_canonicalDilatonCoefficient] using (hc l.val).2.2.1
  | thetaCoefficient l => exact (hc l.val).2.1

lemma finite_data_polynomial_continuousOn (J N : ℕ) (F : MvPolynomial (Index J N) ℝ) :
    ContinuousOn (fun Y => MvPolynomial.eval (value J N Y) F) (Icc (0:ℝ) y₀) := by
  exact (MvPolynomial.continuous_eval F).comp_continuousOn
    (continuousOn_pi.mpr (fun i => finite_data_continuousOn J N i))

lemma polynomial_degree_growth {p : ℕ} {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin p) R) (φ : R →+* ℝ) (D : ℕ)
    (hD : F.totalDegree ≤ D) (d : Fin p → ℕ) :
    |MvPolynomial.eval₂ φ (fun i => (d i:ℝ)) F| ≤
      (∑ v ∈ F.support, |φ (F.coeff v)|)*((∑ i, (d i:ℝ))+1)^D := by
  classical
  let S : ℝ := (∑ i, (d i:ℝ))+1
  have hS : 1 ≤ S := by
    have h : (0:ℝ) ≤ ∑ i, (d i:ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
    dsimp [S]
    linarith
  have hd (i : Fin p) : (d i:ℝ) ≤ S := by
    have hh := Finset.single_le_sum (fun j (_hj : j∈Finset.univ) => (Nat.cast_nonneg (d j) : (0:ℝ)≤d j))
      (Finset.mem_univ i)
    dsimp [S]
    linarith
  rw [MvPolynomial.eval₂_eq]
  calc
    _ ≤ ∑ v ∈ F.support, |φ (F.coeff v)*(∏ i ∈ v.support, (d i:ℝ)^v i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ F.support, |φ (F.coeff v)| *S^D := by
      apply Finset.sum_le_sum
      intro v hv
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ∏ i ∈ v.support,(d i:ℝ)^v i)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ∏ i ∈ v.support, S^v i :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => pow_le_pow_left₀ (by positivity) (hd i) _)
        _ = S^(v.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
        _ ≤ S^D := pow_le_pow_right₀ hS ((MvPolynomial.le_totalDegree hv).trans hD)
    _ = _ := by rw [←Finset.sum_mul]

lemma joint_polynomial_uniform_growth {p : ℕ} {SIndex : Type*} [Fintype SIndex]
    (J N D : ℕ) (F : SIndex → MvPolynomial (Fin p) (MvPolynomial (Index J N) ℝ))
    (hdegree : ∀ σ, (F σ).totalDegree ≤ D) :
    ∃ C : ℝ, 0<C ∧ ∀ Y∈Icc (0:ℝ) y₀, ∀ (σ : SIndex) (d : Fin p → ℕ),
      |MvPolynomial.eval₂ (MvPolynomial.eval (value J N Y)) (fun i => (d i:ℝ)) (F σ)| ≤
        C*((∑ i,(d i:ℝ))+1)^D := by
  classical
  let mass (Y:ℝ) : ℝ := ∑ σ, ∑ v ∈ (F σ).support,
    |MvPolynomial.eval (value J N Y) ((F σ).coeff v)|
  have hmass : ContinuousOn mass (Icc (0:ℝ) y₀) := by
    apply continuousOn_finsetSum
    intro σ _
    apply continuousOn_finsetSum
    intro v _
    exact (finite_data_polynomial_continuousOn J N _).abs
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hmass
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro Y hY σ d
  have hb : (∑ v ∈ (F σ).support, |MvPolynomial.eval (value J N Y) ((F σ).coeff v)|) ≤ max 1 B := by
    calc
      _ ≤ mass Y := Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ σ)
      _ ≤ |mass Y| := le_abs_self _
      _ ≤ B := by simpa only [Real.norm_eq_abs] using hB Y hY
      _ ≤ max 1 B := le_max_right _ _
  exact (polynomial_degree_growth (F σ) (MvPolynomial.eval (value J N Y)) D (hdegree σ) d).trans
    (mul_le_mul_of_nonneg_right hb (by positivity))
end WP.HigherOrder.V5.StrictFiniteData
