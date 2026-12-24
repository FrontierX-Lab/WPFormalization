import Papers.WP.Proof.HigherOrder.V5GaussianActualLatticeError
import Papers.WP.Proof.HigherOrder.V5GaussianSinglePremorseAsymptotic

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_small_common_order (a cap : ℝ) (ha : 0 < a) (hcap : 0 < cap) :
    ∃ cp : ℝ, 0 < cp ∧ cp ≤ cap ∧ 2*cp*Real.log (Real.exp 1/(2*cp)) < a := by
  let F : ℝ → ℝ := fun c => 2*c-(2*c)*Real.log (2*c)
  have hc : Continuous F := (continuous_const.mul continuous_id).sub
    (Real.continuous_mul_log.comp (continuous_const.mul continuous_id))
  have hf0 : F 0=0 := by simp [F]
  have he : ∀ᶠ c : ℝ in 𝓝 0,F c < a := hc.continuousAt.tendsto.eventually (eventually_lt_nhds (by rwa [hf0]))
  obtain ⟨δ,hδ,hδbound⟩ := Metric.eventually_nhds_iff.mp he
  let cp : ℝ := min cap (δ/2)
  have hcp : 0 < cp := lt_min hcap (half_pos hδ)
  have hcpδ : cp < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨cp,hcp,min_le_left _ _,?_⟩
  have hf := hδbound (show dist cp 0 < δ by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hcp]; exact hcpδ)
  have heq : 2*cp*Real.log (Real.exp 1/(2*cp))=F cp := by
    rw [Real.log_div (Real.exp_ne_zero _) (mul_pos (by norm_num) hcp).ne',Real.log_exp]
    dsimp [F]
    ring
  rwa [heq]

lemma gaussian_factorial_majorant_mono (C B Cnew Bnew h : ℝ) (N : ℕ)
    (hB : 0 ≤ B) (hCnew : 0 ≤ Cnew) (hC : C ≤ Cnew) (hBn : B ≤ Bnew) (hh : 0 < h) :
    C*B^N*(N.factorial:ℝ)/h^N ≤ Cnew*Bnew^N*(N.factorial:ℝ)/h^N := by
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul hC (pow_le_pow_left₀ hB hBn N) (pow_nonneg hB N) hCnew) (Nat.cast_nonneg _))
    (pow_nonneg hh.le N)

lemma gaussian_cutoff_control_enlarge {p : ℕ} {Ω U : Set ℂ} {S Bc Yc : ℂ → ℂ} {ν : ℝ}
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (τ C Cnew : ℝ)
    (hcut : GaussianCutoffControl D τ C) (hC : C ≤ Cnew) : GaussianCutoffControl D τ Cnew := by
  refine ⟨hcut.1,hcut.2.1,?_⟩
  intro Y hY
  obtain ⟨hmap,hp,hm,hpath⟩ := hcut.2.2 Y hY
  have he := mul_le_mul_of_nonneg_right hC (sq_nonneg τ)
  exact ⟨hmap,hp.trans he,hm.trans he,hpath⟩

end WP.HigherOrder.V5
