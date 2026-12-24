import Papers.WP.Proof.HigherOrder.V5ActualMarkedRelativeG1
import Papers.WP.Proof.HigherOrder.V5MarkedCoefficientExtension
import Papers.WP.Proof.Analysis.GevreyOneOptimalTruncation

/-! Complete actual marked v5 G1 expansion. The common coefficient family,
actual finite-genus relative and log remainders, and optimal linear-order
truncation all share the same constants and genus threshold. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

def ActualMarkedGevreyOneExtensionPair (a L : ℕ → ℝ → ℝ) (C B : ℝ) : Prop :=
  ∃ (Ω : Set ℂ) (aC LC : ℕ → ℂ → ℂ), IsOpen Ω ∧
    (∀ Y ∈ Icc (0 : ℝ) y₀, (Y : ℂ) ∈ Ω) ∧
    (∀ j, AnalyticOnNhd ℂ (aC j) Ω ∧ AnalyticOnNhd ℂ (LC j) Ω) ∧
    (∀ j Y, Y ∈ Icc (0 : ℝ) y₀ →
      aC j Y = (a j Y : ℂ) ∧ LC j Y = (L j Y : ℂ)) ∧
    (∀ j z, z ∈ Ω → ‖aC j z‖ + ‖LC j z‖ ≤ C * B^j * (j.factorial : ℝ))

lemma marked_gevrey_one_majorant_mono (C₀ B₀ C B h : ℝ) (N : ℕ)
    (hB₀ : 0 ≤ B₀) (hC : 0 ≤ C) (hCC : C₀ ≤ C) (hBB : B₀ ≤ B) (hh : 0 < h) :
    C₀ * B₀^N * (N.factorial : ℝ) / h^N ≤ C * B^N * (N.factorial : ℝ) / h^N := by
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hCC (pow_le_pow_left₀ hB₀ hBB N) (pow_nonneg hB₀ N) hC)
    (Nat.cast_nonneg _)) (pow_nonneg hh.le N)

theorem actual_full_marked_expansion (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ C B c H : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < H ∧
      ActualMarkedGevreyOneExtensionPair (logarithmicMarkedCoefficient P p) (markedCoefficient P p) C B ∧
      (∀ g K : ℕ, H ≤ (complexity g p : ℝ) →
        (K : ℝ) ≤ c*(complexity g p : ℝ) → ∀ Y ∈ Ico (0 : ℝ) y₀,
        |Real.pi*markedF P g p (XR Y)/markedModel g p Y -
          ∑ j ∈ Finset.range (K+1), markedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(complexity g p : ℝ)^(K+1)) ∧
      (∀ g K : ℕ, H ≤ (complexity g p : ℝ) →
        (K : ℝ) ≤ c*(complexity g p : ℝ) → ∀ Y ∈ Ico (0 : ℝ) y₀,
        |Real.log (Real.pi*markedF P g p (XR Y)/markedModel g p Y) -
          ∑ j ∈ Finset.range (K+1), logarithmicMarkedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
            C*B^(K+1)*((K+1).factorial : ℝ)/(complexity g p : ℝ)^(K+1)) ∧
      (∃ c' a C' : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < a ∧ 0 < C' ∧
        ∀ g : ℕ, H ≤ (complexity g p : ℝ) → ∀ Y ∈ Ico (0 : ℝ) y₀,
          |Real.pi*markedF P g p (XR Y)/markedModel g p Y -
            ∑ j ∈ Finset.range (⌊c'*(complexity g p : ℝ)⌋₊+1),
              markedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
                C'*Real.exp (-a*(complexity g p : ℝ))) := by
  obtain ⟨Cp, Bp, hCp, hBp, hpair⟩ := markedCoefficient_common_complex_gevrey_one P p hp
  obtain ⟨Cr, Br, cr, Hr, hCr, hBr, hcr, hHr, hrel⟩ := actual_marked_relative_uniform_gevrey_one P p hp
  obtain ⟨Cl, Bl, cl, Hl, hCl, hBl, hcl, hHl, hlog⟩ := actual_marked_log_uniform_gevrey_one P p hp
  let C := Cp + Cr + Cl
  let B := Bp + Br + Bl
  let c := min cr cl
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < c := lt_min hcr hcl
  obtain ⟨κ, a, Hopt, hκ, hκc, ha, hHopt, hopt⟩ := Analysis.V5.gevreyOne_optimal_scalar B c hB hc
  let H := max (max Hr Hl) Hopt
  have hH : 0 < H := hHopt.trans_le (le_max_right _ _)
  have hHrH : Hr ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hHlH : Hl ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hpC : Cp ≤ C := by dsimp [C]; linarith
  have hrC : Cr ≤ C := by dsimp [C]; linarith
  have hlC : Cl ≤ C := by dsimp [C]; linarith
  have hpB : Bp ≤ B := by dsimp [B]; linarith
  have hrB : Br ≤ B := by dsimp [B]; linarith
  have hlB : Bl ≤ B := by dsimp [B]; linarith
  have hpair' : ActualMarkedGevreyOneExtensionPair
      (logarithmicMarkedCoefficient P p) (markedCoefficient P p) C B := by
    obtain ⟨Ω, aC, LC, hΩ, hcover, ha, hrest, hbound⟩ := hpair
    refine ⟨Ω, aC, LC, hΩ, hcover, ha, hrest, ?_⟩
    intro j z hz
    have hm := marked_gevrey_one_majorant_mono Cp Bp C B 1 j hBp.le hC.le hpC hpB zero_lt_one
    simp only [one_pow, div_one] at hm
    exact (hbound j z hz).trans hm
  have hrelAll : ∀ g K : ℕ, H ≤ (complexity g p : ℝ) →
      (K : ℝ) ≤ c * (complexity g p : ℝ) → ∀ Y ∈ Ico (0 : ℝ) y₀,
      |Real.pi * markedF P g p (XR Y) / markedModel g p Y -
        ∑ j ∈ Finset.range (K+1), markedCoefficient P p j Y / (complexity g p : ℝ)^j| ≤
        C * B^(K+1) * ((K+1).factorial : ℝ) / (complexity g p : ℝ)^(K+1) := by
    intro g K hg hK Y hY
    have hh : (0 : ℝ) < complexity g p := hH.trans_le hg
    have hr := hrel g K (hHrH.trans hg)
      (hK.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)) Y hY
    exact hr.trans (marked_gevrey_one_majorant_mono Cr Br C B _ (K+1) hBr.le hC.le hrC hrB hh)
  refine ⟨C, B, c, H, hC, hB, hc, hH, hpair', hrelAll, ?_, ?_⟩
  · intro g K hg hK Y hY
    have hh : (0 : ℝ) < complexity g p := hH.trans_le hg
    have hl := hlog g K (hHlH.trans hg)
      (hK.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)) Y hY
    have he := hl.trans (marked_gevrey_one_majorant_mono Cl Bl C B _ (K+1) hBl.le hC.le hlC hlB hh)
    simpa only [prefactorLogError] using he
  · refine ⟨κ, a, C, hκ, hκc, ha, hC, ?_⟩
    intro g hg Y hY
    let h : ℝ := complexity g p
    let K := ⌊κ*h⌋₊
    have hh : 0 < h := hH.trans_le hg
    have hgOpt : Hopt ≤ h := (le_max_right _ _).trans hg
    have hK : (K : ℝ) ≤ c*h :=
      (Nat.floor_le (mul_nonneg hκ.le hh.le)).trans (mul_le_mul_of_nonneg_right hκc hh.le)
    have he := hrelAll g K hg hK Y hY
    have ht := hopt h hgOpt
    change B^(K+1) * ((K+1).factorial : ℝ) / h^(K+1) ≤ Real.exp (-a*h) at ht
    apply he.trans
    convert mul_le_mul_of_nonneg_left ht hC.le using 1
    ring

end WP.HigherOrder.V5
