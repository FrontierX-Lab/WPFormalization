import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.GaussianConclusions
import Papers.WP.Proof.Analysis.V5GevreyWindowExtension
import Papers.WP.Proof.Analysis.PoissonNormalizer

set_option maxHeartbeats 1000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis WP.V5.Task2.HigherOrder.Remaining3

lemma actual_poisson_R_log (k : ℕ) (hk : 1 ≤ k) :
    Real.log (poissonR k) = poissonLogNormalizer k := by
  rw [poissonR,←poissonNormalizer_nat k hk,poissonNormalizer,Real.log_exp]

/-- Literal R(k), log R(k), and its inverse have one common single-factorial
remainder. This consumes already proved scalar Gevrey-one results. -/
lemma actual_poisson_R_control : ∃ CR DR cR : ℝ, PoissonRControl CR DR cR := by
  obtain ⟨Cl,Bl,hCl,hBl,hl⟩ := GevreyOneSequence.all_orders _ _
    tendsto_natCast_atTop_atTop _ (GevreyOneSequence.of_real _
      tendsto_natCast_atTop_atTop _ _ poissonLogNormalizer_gevrey_one)
  obtain ⟨Cf,Bf,hCf,hBf,hf⟩ := GevreyOneSequence.all_orders _ _
    tendsto_natCast_atTop_atTop _ (GevreyOneSequence.of_real _
      tendsto_natCast_atTop_atTop _ _ poissonNormalizer_gevrey_one)
  obtain ⟨Ci,Bi,hCi,hBi,hi⟩ := GevreyOneSequence.all_orders _ _
    tendsto_natCast_atTop_atTop _ (GevreyOneSequence.of_real _
      tendsto_natCast_atTop_atTop _ _ poissonNormalizer_inv_gevrey_one)
  let C : ℝ := Cl+Cf+Ci
  let B : ℝ := Bl+Bf+Bi
  have hC : 0 < C := by dsimp only [C];positivity
  have hB : 0 < B := by dsimp only [B];positivity
  have hBlB : Bl ≤ B := by dsimp only [B];linarith only [hBf,hBi]
  have hBfB : Bf ≤ B := by dsimp only [B];linarith only [hBl,hBi]
  have hBiB : Bi ≤ B := by dsimp only [B];linarith only [hBl,hBf]
  refine ⟨C,B,1,hC,hB,by norm_num,?_⟩
  intro k K hk _hK
  have hkr : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hel := hl k hkr K
  have hef := hf k hkr K
  have hei := hi k hkr K
  rw [poissonNormalizer_nat k hk] at hef hei
  rw [actual_poisson_R_log k hk]
  unfold poissonR
  change |poissonLogNormalizer k-inversePowerTruncation poissonStirlingLog K k|+
      |Real.sqrt (2*Real.pi*k)*poissonCenter k-inversePowerTruncation poissonStirlingSeries K k|+
      |(Real.sqrt (2*Real.pi*k)*poissonCenter k)⁻¹-inversePowerTruncation (poissonStirlingSeries⁻¹) K k| ≤ _
  calc
    _ ≤ Cl*Bl^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1)+
        Cf*Bf^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1)+
        Ci*Bi^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1) := add_le_add (add_le_add hel hef) hei
    _ ≤ Cl*B^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1)+
        Cf*B^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1)+
        Ci*B^(K+1)*((K+1).factorial:ℝ)/(k:ℝ)^(K+1) := by gcongr
    _ = _ := by dsimp only [C];ring

end WP.HigherOrder.V5
