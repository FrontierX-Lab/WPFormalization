import Papers.WP.Proof.Analysis.V5Foundations.HarmonicTilt.ActualTiltVarianceSlope
/-! A common actual tilted exponential moment is derived from the original
law. The masses at 0 and 1 retain explicit positive lower bounds. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsTiltedSaddleProof
open WP WP.Analysis WP.V5.Task2.Foundations Set Filter
open scoped Topology

lemma real_power_le_half_exp (ρ t:ℝ) (hρ:0 ≤ ρ) (hρt:ρ ≤ Real.exp (t/2)) (n:ℕ) :
    ρ^n ≤ Real.exp ((t/2)*n) := by
  have he := pow_le_pow_left₀ hρ hρt n
  rw [←Real.exp_nat_mul] at he
  convert he using 1
  congr 1
  ring

lemma actual_tilt_uniform_exponential :
    ∃ R t c C:ℝ,1 < R ∧ 0 < t ∧ 0 < c ∧ 0 < C ∧
      ∀ Y∈Icc (0:ℝ) y₀,∀ ρ∈Ioo (0:ℝ) R,
        c ≤ tiltedNormalizer Y ρ ∧ tiltedNormalizer Y ρ ≤ C ∧
        c/C ≤ tiltedMass Y ρ 0 ∧ ρ*c/C ≤ tiltedMass Y ρ 1 ∧
        Summable (fun n:ℕ => Real.exp (t*n)*tiltedMass Y ρ n) ∧
        (∑'n:ℕ,Real.exp (t*n)*tiltedMass Y ρ n) ≤ C/c := by
  obtain ⟨η,hη,hzero⟩ := barH_uniform_zero_free
  obtain ⟨t,B,ht,hB,hExp⟩ := harmonicMass_exponential_uniform
  obtain ⟨c,D,s,hc,hD,hs,hq⟩ := harmonic_uniform_bounds
  let R := min (1+η/2) (Real.exp (t/2))
  have hR : 1 < R := lt_min (by linarith) (Real.one_lt_exp_iff.mpr (by positivity))
  refine ⟨R,t/2,c,B,hR,by positivity,hc,hB,?_⟩
  intro Y hY ρ hρ
  have hρpos : 0 < ρ := hρ.1
  have hρExp : ρ ≤ Real.exp (t/2) := hρ.2.le.trans (min_le_right _ _)
  have hρOuter : ρ < 1+η := by have hh := hρ.2.trans_le (min_le_left _ _);linarith
  have hZ := actual_tilt_normalizer_pos hη hzero Y hY ρ hρ.1.le hρOuter
  have hWeighted := harmonicMass_hasSum_weighted hη hzero Y hY ρ (by rw [abs_of_pos hρ.1];exact hρOuter)
  have hlow0 := hWeighted.summable.le_tsum 0 (fun n _ => mul_nonneg (harmonicMass_pos Y hY n).le (pow_nonneg hρ.1.le n))
  rw [hWeighted.tsum_eq] at hlow0
  simp only [pow_zero,mul_one] at hlow0
  have hcZ : c ≤ tiltedNormalizer Y ρ := (hq Y hY).1.trans hlow0
  have hraw (n:ℕ) : harmonicMass Y n*ρ^n ≤ Real.exp (t*n)*harmonicMass Y n := by
    have hp := real_power_le_half_exp ρ t hρ.1.le hρExp n
    have he : Real.exp ((t/2)*n) ≤ Real.exp (t*n) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht.le (show (0:ℝ) ≤ (n:ℝ) from Nat.cast_nonneg n)])
    have hh := mul_le_mul_of_nonneg_left (hp.trans he) (harmonicMass_pos Y hY n).le
    simpa only [mul_comm] using hh
  have hupperZ : tiltedNormalizer Y ρ ≤ B := by
    calc
      _ = ∑'n:ℕ,harmonicMass Y n*ρ^n := hWeighted.tsum_eq.symm
      _ ≤ ∑'n:ℕ,Real.exp (t*n)*harmonicMass Y n :=
        Summable.tsum_le_tsum hraw hWeighted.summable (hExp Y hY).1.summable
      _ ≤ B := (hExp Y hY).1.tsum_eq.trans_le (hExp Y hY).2
  have h0 : c/B ≤ tiltedMass Y ρ 0 := by
    unfold tiltedMass
    simp only [pow_zero,mul_one]
    exact (div_le_div_of_nonneg_right (hq Y hY).1 hB.le).trans
      (div_le_div_of_nonneg_left (harmonicMass_pos Y hY 0).le hZ hupperZ)
  have h1 : ρ*c/B ≤ tiltedMass Y ρ 1 := by
    unfold tiltedMass
    simp only [pow_one]
    have hh : ρ*c ≤ harmonicMass Y 1*ρ := by
      have hh0 := mul_le_mul_of_nonneg_left (hq Y hY).2.1 hρpos.le
      nlinarith [hh0]
    exact (div_le_div_of_nonneg_right hh hB.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (harmonicMass_pos Y hY 1).le hρpos.le : 0 ≤ harmonicMass Y 1*ρ) hZ hupperZ)
  have hpoint (n:ℕ) : Real.exp ((t/2)*n)*tiltedMass Y ρ n ≤
      (Real.exp (t*n)*harmonicMass Y n)/tiltedNormalizer Y ρ := by
    have hp := real_power_le_half_exp ρ t hρ.1.le hρExp n
    have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ Real.exp ((t/2)*n)*harmonicMass Y n by positivity [harmonicMass_pos Y hY n])
    have he : Real.exp ((t/2)*n)*Real.exp ((t/2)*n)=Real.exp (t*n) := by
      rw [←Real.exp_add]
      congr 1
      ring
    have hn : Real.exp ((t/2)*n)*harmonicMass Y n*ρ^n ≤ Real.exp (t*n)*harmonicMass Y n := by
      calc
        _ ≤ Real.exp ((t/2)*n)*harmonicMass Y n*Real.exp ((t/2)*n) := hh
        _ = _ := by rw [mul_right_comm,he]
    unfold tiltedMass
    convert div_le_div_of_nonneg_right hn hZ.le using 1
    ring
  have hsumm : Summable (fun n:ℕ => Real.exp ((t/2)*n)*tiltedMass Y ρ n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (Real.exp_nonneg _) ((actual_tilt_law hη hzero Y hY ρ hρ.1 hρOuter).1 n).le)
      hpoint ((hExp Y hY).1.summable.div_const (tiltedNormalizer Y ρ))
  refine ⟨hcZ,hupperZ,h0,h1,hsumm,?_⟩
  calc
    _ ≤ ∑'n:ℕ,(Real.exp (t*n)*harmonicMass Y n)/tiltedNormalizer Y ρ :=
      Summable.tsum_le_tsum hpoint hsumm ((hExp Y hY).1.summable.div_const _)
    _ = (harmonicPGF Y (Real.exp t)).re/tiltedNormalizer Y ρ := by
      rw [tsum_div_const,(hExp Y hY).1.tsum_eq]
    _ ≤ B/tiltedNormalizer Y ρ := div_le_div_of_nonneg_right (hExp Y hY).2 hZ.le
    _ ≤ B/c := div_le_div_of_nonneg_left hB.le hc hcZ

end WP.V5.FoundationsTiltedSaddleProof
