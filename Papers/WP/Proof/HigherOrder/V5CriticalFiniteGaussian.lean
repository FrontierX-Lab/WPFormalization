import Papers.WP.Proof.HigherOrder.V5CriticalMorseDomain
import Papers.WP.Proof.HigherOrder.V5FixedMorseExtraction

/-! The same original critical finite Morse integral has a one-factorial
Gaussian expansion at every sufficiently small fixed cutoff, uniformly in
the complex critical parameter. This is a finite model theorem, not the
comparison with the actual generating function. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace WP.Analysis.V5
lemma critical_finite_model_gaussian_gevrey_one
    (d : CriticalGaussianCoordinateData) (Q : ℂ → ℂ) (p : ℕ) (f : ℕ → ℂ → ℂ)
    (Ω : Set ℂ) (C B : ℝ) (hQ : AnalyticAt ℂ Q 0) (hQ0 : Q 0 = 1)
    (hΩ : IsOpen Ω) (hcover : (y₀ : ℂ) ∈ Ω) (hC : 0 < C) (hB : 0 < B)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) Ω)
    (hbound : ∀ j z, z ∈ Ω → ‖f j z‖ ≤ C * B^j * (j.factorial : ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ ∈ Ioc (0 : ℝ) ρ, ∃ A E c H : ℝ,
      0 < A ∧ 0 < E ∧ 0 < c ∧ 0 < H ∧ ∀ δ : ℂ, ‖δ‖ < ρ →
      ∀ h : ℝ, H ≤ h → ∀ J K : ℕ, K ≤ J → B * ((J : ℝ) + 1) / h ≤ 1 / 2 →
        (K : ℝ) ≤ c * h →
      ‖finiteMorseSourceIntegral (fun u : ℂ => d.kernel.centeredPhase d.L d.q (δ,u))
          (fun j u => d.preMorseAmplitude Q p f j (δ,u)) h τ J -
        (Real.sqrt (2 * Real.pi) : ℂ) * ∑ j ∈ Finset.range (K + 1),
          gaussianModelCoefficient (fun s u => d.modelAmplitude Q p f s (δ,u)) j /
            (h : ℂ) ^ j‖ ≤ A * E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1) := by
  obtain ⟨W,ρ,R,S,D,Cw,hρ,hR,hS,hD,hCw,hρR,hρS,hdata⟩ :=
    critical_uniform_morse_model_domain_gevrey_one d Q p f Ω C B hQ hQ0 hΩ hcover hC hB hf hbound
  refine ⟨ρ,hρ,?_⟩
  intro τ hτ
  have ht : 0 < τ := hτ.1
  have hτR : τ ≤ R / 2 := hτ.2.trans hρR
  have hτR' : τ < R := hτR.trans_lt (half_lt_self hR)
  have hτS : τ < S := hτ.2.trans_lt hρS
  obtain ⟨Ag, Eg, c, Hg, hAg, hEg, hc, hHg, hgauss⟩ :=
    gaussian_model_uniform_gevrey_one_linear_window D B R τ
      hD.le hB.le hR hτ.1 hτR
  let b : ℝ := τ ^ 2 / 4
  let Qcost : ℝ := 4 * D * Cw * τ ^ 2 * (2 / b)
  let E : ℝ := Eg + (b / 2)⁻¹
  let A : ℝ := Ag + Qcost + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hQ : 0 ≤ Qcost := by dsimp [Qcost]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hEgE : Eg ≤ E := by dsimp [E]; exact le_add_of_nonneg_right (inv_nonneg.mpr (half_pos hb).le)
  have hiE : (b / 2)⁻¹ ≤ E := by dsimp [E]; linarith
  refine ⟨A, E, c, max Hg 1, hA, hE, hc, hHg.trans_le (le_max_left _ _), ?_⟩
  intro δ hδ h hhH J K hKJ hwin hK
  have hhg : Hg ≤ h := (le_max_left _ _).trans hhH
  have hh1 : 1 ≤ h := (le_max_right _ _).trans hhH
  have hh : 0 < h := zero_lt_one.trans_le hh1
  obtain ⟨hφ, hU, hmap, hphase, hpre, hpost, htrans, hpostB, hend⟩ := hdata δ hδ
  obtain ⟨hpq, hnq, hpq4, hnq4, hp, hn, hUp, hUn⟩ := hend τ hτ
  let ep : ℂ := W (δ,(τ : ℂ)) - (τ : ℂ)
  let en : ℂ := W (δ,-(τ : ℂ)) + (τ : ℂ)
  have heP : (τ : ℂ) + ep = W (δ,(τ : ℂ)) := by dsimp [ep]; ring
  have heN : -(τ : ℂ) + en = W (δ,-(τ : ℂ)) := by dsimp [en]; ring
  have hconnector := uniform_finite_morse_gevrey_one_connector_bound
    (fun u : ℂ => d.kernel.centeredPhase d.L d.q (δ,u)) (fun u : ℂ => d.U (δ,u))
    (fun s u => d.preMorseAmplitude Q p f s (δ,u))
    (fun s u => d.modelAmplitude Q p f s (δ,u))
    D B Cw h τ R S J ep en hD.le hB.le hCw.le hh hτ.1 hτR' hτS
    hφ (fun s _ => hpre s)
    (fun s _ => (hpost s).mono Metric.ball_subset_closedBall)
    hU hmap
    (fun u hu => ⟨hphase u hu, fun s _ => htrans s u hu⟩)
    (fun s _ u hu => hpostB s u (Metric.ball_subset_closedBall hu)) hwin hpq4 hnq4
    (by dsimp [ep,en]; linarith) (by rw [heP]; exact hp) (by rw [heN]; exact hn)
    (by rw [heP]; exact hUp) (by rw [heN]; exact hUn)
  have hg := hgauss (fun s u => d.modelAmplitude Q p f s (δ,u))
    hpost hpostB h hhg J K hKJ hwin hK
  rw [gaussian_polynomial_amplitudes_regroup] at hg
  have hphase : -(h / 4) * τ ^ 2 = -b * h := by dsimp [b]; ring
  rw [hphase] at hconnector
  have hsqrt := linear_sqrt_exponential_bound b h hb hh1
  have hexp := exp_neg_linear_gevrey_one_bound (b / 2) h (half_pos hb) hh (K + 1)
  have hcost : 4 * D * Cw * Real.sqrt h * τ ^ 2 * Real.exp (-b * h) ≤
      Qcost * (E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) := by
    calc
      _ = (4 * D * Cw * τ ^ 2) * (Real.sqrt h * Real.exp (-b * h)) := by ring
      _ ≤ (4 * D * Cw * τ ^ 2) * ((2 / b) * Real.exp (-(b / 2) * h)) := by gcongr
      _ = Qcost * Real.exp (-(b / 2) * h) := by dsimp [Qcost]; ring
      _ ≤ Qcost * ((b / 2)⁻¹ ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) :=
        mul_le_mul_of_nonneg_left hexp hQ
      _ ≤ _ := by gcongr
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hconnector.trans hcost) hg) |>.trans
  calc
    _ ≤ Qcost * (E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) +
        Ag * E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1) := by gcongr
    _ = (Ag + Qcost) * (E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) := by ring
    _ ≤ _ := by
      have hle : Ag + Qcost ≤ A := by dsimp [A]; linarith
      have hz : 0 ≤ E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1) := by positivity
      convert mul_le_mul_of_nonneg_right hle hz using 1; ring

end WP.Analysis.V5
