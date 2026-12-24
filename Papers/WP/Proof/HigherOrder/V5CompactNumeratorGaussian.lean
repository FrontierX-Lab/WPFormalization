import Papers.WP.Proof.HigherOrder.V5CompactNumerator
import Papers.WP.Proof.HigherOrder.V5CompactGaussianPatching
/-! A fixed spatial cutoff gives single-factorial, linear-window extraction
for the literal original finite marked model and CG2 numerator. This is a
finite-source theorem, distinct from comparison with the actual Phi function. -/
noncomputable section
namespace WP.Analysis.V5
open Set Filter MeasureTheory
open scoped Topology

lemma compact_original_numerator_uniform_gaussian_gevrey_one
    (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) (a b : ℝ)
    (ha : 0 < a) (_hab : a ≤ b) (hbc : b < xCritical)
    (S l Bc : ℂ → ℂ) (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C B : ℝ)
    (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω)
    (hC : 0 < C) (hB : 0 < B) (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω)
    (hfr : ∀ j Y, Y ∈ Icc (0 : ℝ) y₀ → f j (Y : ℂ) =
      (HigherOrder.markedCoefficient P p j Y : ℂ))
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C * B^j * (j.factorial : ℝ))
    (hdata : ∀ x ∈ Icc a b, AnalyticAt ℂ S (x : ℂ) ∧ AnalyticAt ℂ l (x : ℂ) ∧
      ((fun t : ℝ => S (t : ℂ)) =ᶠ[𝓝 x] (fun t : ℝ => (extractionS t : ℂ))) ∧
      l (x : ℂ) = ((Real.sqrt (WP.euler WP.Psi x))⁻¹ : ℝ) ∧
      ∀ᶠ q : ℂ in 𝓝 (x : ℂ), (l q)^2 * ((complexEuler^[2]) S) q = 1)
    (hBc : ∀ x ∈ Ico (0 : ℝ) xCritical,
      AnalyticAt ℂ Bc (x : ℂ) ∧ Bc (x : ℂ) = (extractionB p x : ℂ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ ∈ Ioc (0 : ℝ) ρ, ∃ A E c H : ℝ,
      0 < A ∧ 0 < E ∧ 0 < c ∧ 0 < H ∧
      ∀ x ∈ Icc a b, ∀ h : ℝ, H ≤ h → ∀ J K : ℕ, K ≤ J →
        B * ((J : ℝ) + 1) / h ≤ 1 / 2 → (K : ℝ) ≤ c * h →
        ‖finiteMorseSourceIntegral (fun u : ℂ => centeredExponentialPhase S l ((x : ℂ),u))
            (fun s u => compactPremorseAmplitude P Bc l f s ((x : ℂ),u))
            h τ J -
          (Real.sqrt (2*Real.pi) : ℂ) * ∑ j ∈ Finset.range (K+1),
            ((PowerSeries.coeff (2*j) (HigherOrder.extractionNumerator P p x) : ℝ) : ℂ) / (h : ℂ)^j‖ ≤
          A * E^(K+1) * ((K+1).factorial : ℝ) / h^(K+1) := by
  let err : ℝ → ℝ → ℝ → ℕ → ℕ → ℝ := fun x τ h J K =>
    ‖finiteMorseSourceIntegral (fun u : ℂ => centeredExponentialPhase S l ((x : ℂ),u))
        (fun s u => compactPremorseAmplitude P Bc l f s ((x : ℂ),u))
        h τ J -
      (Real.sqrt (2*Real.pi) : ℂ) * ∑ j ∈ Finset.range (K+1),
        ((PowerSeries.coeff (2*j) (HigherOrder.extractionNumerator P p x) : ℝ) : ℂ) / (h : ℂ)^j‖
  let budget : ℝ → ℕ → ℕ → Prop := fun h J _ => B * ((J : ℝ) + 1) / h ≤ 1 / 2
  have hpoint (x : ℝ) (hx : x ∈ Icc a b) : x ∈ Ioo (0 : ℝ) xCritical :=
    ⟨ha.trans_le hx.1, hx.2.trans_lt hbc⟩
  apply compact_gevrey_one_remainder_patching (Icc a b) isCompact_Icc err budget
  intro x0 hx0
  obtain ⟨d, hstrong⟩ := exists_compact_morse_model_domain_at_gevrey_one P p S l Bc x0 (hpoint x0 hx0)
    (hdata x0 hx0).1 (hdata x0 hx0).2.1 (hBc x0 ⟨(hpoint x0 hx0).1.le,(hpoint x0 hx0).2⟩).1
    (hBc x0 ⟨(hpoint x0 hx0).1.le,(hpoint x0 hx0).2⟩).2 (hdata x0 hx0).2.2.2.2
    Ω f C B hΩ hcover hC hB hf hbound
  let U : Set ℝ := {x | ‖(x : ℂ) - (x0 : ℂ)‖ < d.rho}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hxU : x0 ∈ U := by simpa only [U,mem_ofPred_eq,sub_self,norm_zero] using d.rho_pos
  refine ⟨U,d.rho,hU,hxU,d.rho_pos,?_⟩
  intro τ hτ
  obtain ⟨A,E,c,H,hA,hE,hc,hH,he⟩ := fixed_morse_source_gevrey_one d hB hstrong τ hτ
  refine ⟨A,E,c,H,hA,hE,hc,hH,?_⟩
  intro x hx h hh J K hKJ hbudget hK
  let δ : ℂ := (x : ℂ) - (x0 : ℂ)
  have hδ : ‖δ‖ < d.rho := hx.2
  have hadd : (x0 : ℂ) + δ = (x : ℂ) := by dsimp [δ]; ring
  have hnum := compact_raw_numerator_coefficients_of_domain P p hp S l Bc (x0 : ℂ) Ω f B
    hΩ hcover hf hfr hBc d δ hδ x (hpoint x hx.1) hadd
    (hdata x hx.1).1 (hdata x hx.1).2.2.1 (hdata x hx.1).2.2.2.1
    (hdata x hx.1).2.2.2.2.self_of_nhds
  have herr := he δ hδ h hh J K hKJ hbudget hK
  have hpoly : (∑ j ∈ Finset.range (K+1),
      gaussianModelCoefficient (fun s u => morseTransformedAmplitude
        (compactMorseBase Bc l x0) (compactMorseParameter P l x0) f d.U s (δ,u)) j / (h : ℂ)^j) =
      ∑ j ∈ Finset.range (K+1),
        ((PowerSeries.coeff (2*j) (HigherOrder.extractionNumerator P p x) : ℝ) : ℂ) / (h : ℂ)^j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hnum j]
  rw [hpoly] at herr
  simpa only [err,compactMorsePhase,morseSourceAmplitude,compactMorseBase,
    compactMorseParameter,compactPremorseAmplitude,hadd] using herr
end WP.Analysis.V5
