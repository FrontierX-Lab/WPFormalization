import Papers.WP.Proof.HigherOrder.V5FixedMorseExtraction
import Papers.WP.Proof.Volumes.CompactNumeratorBounds

/-! Actual compact physical Morse domains and the original CG2 numerator
coefficients retain the given marked family and have a genuine Gevrey-one
bound. The common marked-family producer and actual Phi comparison remain
separate; no canonical extraction remainder is an input here. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace WP.Analysis.V5
lemma exists_compact_morse_model_domain_at_gevrey_one (P : PsiTheory) (p : ℕ)
    (S l Bc : ℂ → ℂ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) xCritical)
    (hS : AnalyticAt ℂ S (x : ℂ)) (hl : AnalyticAt ℂ l (x : ℂ))
    (hBc : AnalyticAt ℂ Bc (x : ℂ)) (hBcr : Bc (x : ℂ) = (extractionB p x : ℂ))
    (hnorm : ∀ᶠ q : ℂ in 𝓝 (x : ℂ), (l q)^2 * ((complexEuler^[2]) S) q = 1)
    (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (C B : ℝ) (hΩ : IsOpen Ω)
    (hcover : ∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω)
    (hC : 0 < C) (hB : 0 < B) (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω)
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C * B^j * (j.factorial : ℝ)) :
    ∃ d : NormalizedMorseModelDomain (compactMorsePhase S l x)
      (compactMorseBase Bc l x) (compactMorseParameter P l x) f B,
      ∀ δ : ℂ, ‖δ‖ < d.rho → ∀ j u, u ∈ Metric.closedBall (0 : ℂ) d.R →
        ‖morseTransformedAmplitude (compactMorseBase Bc l x) (compactMorseParameter P l x)
          f d.U j (δ,u)‖ ≤ d.D * B ^ j * (j.factorial : ℝ) := by
  let T : ℂ × ℂ → ℂ × ℂ := fun z => ((x : ℂ) + z.1, z.2)
  have hT : AnalyticAt ℂ T (0, 0) :=
    (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
  have hT0 : T (0, 0) = ((x : ℂ), 0) := by simp [T]
  have harg : AnalyticAt ℂ (fun z : ℂ × ℂ => compactModelPoint l (T z)) (0, 0) :=
    (compactModelPoint_analyticAt l (x : ℂ) hl).comp_of_eq hT hT0
  have harg0 : compactModelPoint l (T (0, 0)) = (x : ℂ) := by
    rw [hT0, compactModelPoint_axis]
  have hn : Bc (x : ℂ) ≠ 0 := by
    rw [hBcr]
    exact_mod_cast (extractionB_pos_interior p x ⟨hx.1.le, hx.2⟩).ne'
  have hbase : AnalyticAt ℂ (compactMorseBase Bc l x) (0, 0) :=
    (hBc.comp_of_eq harg harg0).div
      (hBc.comp_of_eq (analyticAt_const.add analyticAt_fst) (by simp)) (by simpa using hn)
  have hxN : ‖(x : ℂ)‖ < xCritical := by
    rw [Complex.norm_of_nonneg hx.1.le]
    exact hx.2
  have hpar : AnalyticAt ℂ (compactMorseParameter P l x) (0, 0) :=
    (PositiveConvolution.planarInverse_analyticAt P (x : ℂ) hxN).comp_of_eq harg harg0
  have hpar0 : compactMorseParameter P l x (0, 0) ∈ Ω := by
    change PositiveConvolution.planarInverse P (compactModelPoint l (T (0, 0))) ∈ Ω
    rw [harg0, PositiveConvolution.planarInverse_ofReal P x ⟨hx.1.le, hx.2⟩]
    have hY := (inverseY_branch x ⟨hx.1.le, hx.2⟩).1
    exact hcover _ ⟨hY.1, hY.2.le⟩
  exact exists_normalized_morse_model_domain_gevrey_one (compactMorsePhase S l x)
    (compactMorseBase Bc l x) (compactMorseParameter P l x)
    (centeredExponentialPhase_shifted_analyticAt S l x hS hl) hbase hpar
    (centeredExponentialPhase_shifted_normalized_jets S l x hS hnorm)
    Ω f C B hΩ hpar0 hC hB hf hbound

lemma compact_original_numerator_uniform_gevrey_one_coefficient_bound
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
    ∃ Cn Bn : ℝ, 0 < Cn ∧ 0 < Bn ∧ ∀ x ∈ Icc a b, ∀ j : ℕ,
      |PowerSeries.coeff j (extractionEvenNumerator P p x)| ≤ Cn * Bn^j * (j.factorial : ℝ) := by
  apply compact_geometric_coefficient_patching (Icc a b) isCompact_Icc
    (fun x j => |PowerSeries.coeff j (extractionEvenNumerator P p x)|)
    (fun j => (j.factorial : ℝ)) (fun j => Nat.cast_nonneg j.factorial)
  intro x0 hx0
  have hpoint (x : ℝ) (hx : x ∈ Icc a b) : x ∈ Ioo (0 : ℝ) xCritical :=
    ⟨ha.trans_le hx.1, hx.2.trans_lt hbc⟩
  obtain ⟨d, hstrong⟩ := exists_compact_morse_model_domain_at_gevrey_one P p S l Bc x0 (hpoint x0 hx0)
    (hdata x0 hx0).1 (hdata x0 hx0).2.1 (hBc x0 ⟨(hpoint x0 hx0).1.le,(hpoint x0 hx0).2⟩).1
    (hBc x0 ⟨(hpoint x0 hx0).1.le,(hpoint x0 hx0).2⟩).2 (hdata x0 hx0).2.2.2.2
    Ω f C B hΩ hcover hC hB hf hbound
  let U : Set ℝ := {x | ‖(x : ℂ) - (x0 : ℂ)‖ < d.rho}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hxU : x0 ∈ U := by simpa only [U,mem_ofPred_eq,sub_self,norm_zero] using d.rho_pos
  let Bn : ℝ := 2 * max B (2/d.R^2)
  have hBn : 0 < Bn := mul_pos (by norm_num) (hB.trans_le (le_max_left _ _))
  refine ⟨U,d.D,Bn,hU,hxU,d.D_pos,hBn,?_⟩
  intro x hx j
  let δ : ℂ := (x : ℂ) - (x0 : ℂ)
  have hδ : ‖δ‖ < d.rho := hx.2
  have hadd : (x0 : ℂ) + δ = (x : ℂ) := by dsimp [δ]; ring
  have hnum := compact_raw_numerator_coefficients_of_domain P p hp S l Bc (x0 : ℂ) Ω f B
    hΩ hcover hf hfr hBc d δ hδ x (hpoint x hx.1) hadd
    (hdata x hx.1).1 (hdata x hx.1).2.2.1 (hdata x hx.1).2.2.2.1
    (hdata x hx.1).2.2.2.2.self_of_nhds
  have he := gaussian_model_coefficients_gevrey_one
    (fun s u => morseTransformedAmplitude (compactMorseBase Bc l x0)
      (compactMorseParameter P l x0) f d.U s (δ,u)) d.D B d.R d.D_pos.le hB.le d.R_pos
    (d.post_diff δ hδ) (fun s u hu => hstrong δ hδ s u (Metric.sphere_subset_closedBall hu)) j
  rw [←hnum j] at he
  simpa only [extractionEvenNumerator,PowerSeries.coeff_mk,Complex.norm_real,Real.norm_eq_abs] using he

end WP.Analysis.V5
