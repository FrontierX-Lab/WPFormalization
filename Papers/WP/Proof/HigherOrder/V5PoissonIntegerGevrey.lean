import Papers.WP.Proof.Analysis.V5GevreyWindowExtension
import Papers.WP.Proof.Analysis.PoissonNormalizer

noncomputable section
namespace WP.HigherOrder.V5
open Filter PowerSeries

lemma poisson_integer_normalizers_all_orders :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ k K : ℕ, 1 ≤ k →
      |Real.sqrt (2*Real.pi*k)*poissonCenter k-
        Analysis.inversePowerTruncation poissonStirlingSeries K k|+
      |(Real.sqrt (2*Real.pi*k)*poissonCenter k)⁻¹-
        Analysis.inversePowerTruncation (poissonStirlingSeries⁻¹) K k| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1) := by
  obtain ⟨Cf,Bf,hCf,hBf,hf⟩ := Analysis.GevreyOneSequence.all_orders _ _
    tendsto_natCast_atTop_atTop _ (Analysis.GevreyOneSequence.of_real _
      tendsto_natCast_atTop_atTop _ _ Analysis.poissonNormalizer_gevrey_one)
  obtain ⟨Ci,Bi,hCi,hBi,hi⟩ := Analysis.GevreyOneSequence.all_orders _ _
    tendsto_natCast_atTop_atTop _ (Analysis.GevreyOneSequence.of_real _
      tendsto_natCast_atTop_atTop _ _ Analysis.poissonNormalizer_inv_gevrey_one)
  let C : ℝ := Cf+Ci
  let B : ℝ := Bf+Bi
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hBfB : Bf ≤ B := by dsimp [B]; linarith
  have hBiB : Bi ≤ B := by dsimp [B]; linarith
  refine ⟨C,B,hC,hB,?_⟩
  intro k K hk
  have hkr : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hef := hf k hkr K
  have hei := hi k hkr K
  rw [Analysis.poissonNormalizer_nat k hk] at hef hei
  calc
    _ ≤ Cf*Bf^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1)+
        Ci*Bi^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1) := add_le_add hef hei
    _ ≤ Cf*B^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1)+
        Ci*B^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1) := by gcongr
    _ = _ := by dsimp [C]; ring

lemma poisson_scaled_normalizers_joint (a : ℝ) (ha : 0 < a) :
    ∃ c C B H : ℝ, 0 < c ∧ 0 < C ∧ 0 < B ∧ 0 < H ∧
      ∀ (k K : ℕ) (h : ℝ), H ≤ h → a*h ≤ (k:ℝ) → (K:ℝ) ≤ c*h →
        |Real.sqrt (2*Real.pi*k)*poissonCenter k-
          Analysis.inversePowerTruncation poissonStirlingSeries K k|+
        |(Real.sqrt (2*Real.pi*k)*poissonCenter k)⁻¹-
          Analysis.inversePowerTruncation (poissonStirlingSeries⁻¹) K k| ≤
          C*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by
  obtain ⟨Cf,Bf,cf,Hf,hCf,hBf,hcf,hHf,hf⟩ := Analysis.poissonNormalizer_uniform_error a ha
  obtain ⟨Ci,Bi,ci,Hi,hCi,hBi,hci,hHi,hi⟩ := Analysis.poissonNormalizer_inv_uniform_error a ha
  let c : ℝ := min cf ci
  let C : ℝ := Cf+Ci
  let B : ℝ := Bf+Bi
  let H : ℝ := max Hf Hi
  have hc : 0 < c := lt_min hcf hci
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hH : 0 < H := hHf.trans_le (le_max_left _ _)
  have hBfB : Bf ≤ B := by dsimp [B]; linarith
  have hBiB : Bi ≤ B := by dsimp [B]; linarith
  refine ⟨c,C,B,H,hc,hC,hB,hH,?_⟩
  intro k K h hh hk hK
  have hp : 0 < h := hH.trans_le hh
  have hKf : (K:ℝ) ≤ cf*h := hK.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le)
  have hKi : (K:ℝ) ≤ ci*h := hK.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le)
  calc
    _ ≤ Cf*Bf^(K+1)*((K+1).factorial:ℝ)/h^(K+1)+
        Ci*Bi^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := add_le_add
      (hf k K h ((le_max_left _ _).trans hh) hk hKf)
      (hi k K h ((le_max_right _ _).trans hh) hk hKi)
    _ ≤ Cf*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1)+
        Ci*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by gcongr
    _ = _ := by dsimp [C]; ring

end WP.HigherOrder.V5
