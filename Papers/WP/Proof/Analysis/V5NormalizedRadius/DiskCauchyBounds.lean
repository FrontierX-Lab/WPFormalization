import Papers.WP.Proof.Analysis.V5NormalizedRadius.ActualTiltJets
import Papers.WP.Proof.Analysis.UniformTaylorRemainder

/-! Ordinary Cauchy estimates on the actual factor-two disk. The zero first
phase jets and zero amplitude constant give quantitative quadratic and linear
bounds on the entire smaller closed disk, including its boundary. -/
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius
open WP WP.Analysis Set Filter
open scoped Topology

lemma disk_zero_jet_bounds (ρ T : ℝ) (hρ : 0 < ρ) (hT : 0 ≤ T) (φ ψ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.closedBall 0 (2*ρ)))
    (hψ : AnalyticOnNhd ℂ ψ (Metric.closedBall 0 (2*ρ)))
    (hb : ∀ z : ℂ, ‖z‖ ≤ 2*ρ → ‖φ z‖+‖ψ z‖ ≤ T)
    (hφ0 : WP.coeff φ 0=0) (hφ1 : WP.coeff φ 1=0) (hψ0 : WP.coeff ψ 0=0) :
    ∀ z : ℂ, ‖z‖ ≤ ρ → ‖φ z‖ ≤ T*‖z‖^2/ρ^2 ∧ ‖ψ z‖ ≤ T*‖z‖/ρ := by
  have hφcircle : ∀ z ∈ Metric.sphere (0:ℂ) (2*ρ), ‖φ z‖ ≤ T := by
    intro z hz
    have hn : ‖z‖=2*ρ := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    exact (le_add_of_nonneg_right (norm_nonneg (ψ z))).trans (hb z hn.le)
  have hψcircle : ∀ z ∈ Metric.sphere (0:ℂ) (2*ρ), ‖ψ z‖ ≤ T := by
    intro z hz
    have hn : ‖z‖=2*ρ := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    exact (le_add_of_nonneg_left (norm_nonneg (φ z))).trans (hb z hn.le)
  intro z hz
  have hφb := complex_taylor_remainder_bound φ (2*ρ) T (by positivity) hT hφ.differentiableOn hφcircle 2 z (by linarith)
  have hψb := complex_taylor_remainder_bound ψ (2*ρ) T (by positivity) hT hψ.differentiableOn hψcircle 1 z (by linarith)
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,hφ0,hφ1,hψ0,
    zero_mul,add_zero,sub_zero,pow_one] at hφb hψb
  refine ⟨hφb.trans ?_,hψb.trans_eq ?_⟩
  · have he : 2*T*(‖z‖/(2*ρ))^2=T*‖z‖^2/(2*ρ^2) := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_left (mul_nonneg hT (sq_nonneg _)) (sq_pos_of_pos hρ) (by nlinarith only [sq_nonneg ρ])
  · field_simp

lemma actual_disk_euler_bounds (p : ℕ) (x ρ A : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hρ : 0 < ρ) (hA : 0 < A) (φ ψ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.closedBall 0 (2*ρ)))
    (hψ : AnalyticOnNhd ℂ ψ (Metric.closedBall 0 (2*ρ)))
    (htrace : ∀ s : ℝ, |s| ≤ ρ →
      φ s=((extractionS (x*Real.exp s)-extractionS x-Psi x*s:ℝ):ℂ) ∧
      ψ s=((Real.log (extractionB p (x*Real.exp s))-Real.log (extractionB p x):ℝ):ℂ))
    (hb : ∀ z : ℂ, ‖z‖ ≤ 2*ρ → ‖φ z‖+‖ψ z‖ ≤ A*x) :
    (∀ z : ℂ, ‖z‖ ≤ ρ → ‖φ z‖ ≤ A*x*‖z‖^2/ρ^2 ∧ ‖ψ z‖ ≤ A*x*‖z‖/ρ) ∧
    (∀ m : ℕ, 2 ≤ m → |((euler^[m]) extractionS) x| ≤ A*(m.factorial:ℝ)*x/ρ^m) ∧
    (∀ m : ℕ, 1 ≤ m → |((euler^[m]) (fun t => Real.log (extractionB p t))) x| ≤ A*(m.factorial:ℝ)*x/ρ^m) := by
  have hzero : (0:ℂ) ∈ Metric.closedBall 0 (2*ρ) := Metric.mem_closedBall_self (by positivity)
  obtain ⟨hφ0,hφ1,hψ0,hφj,hψj⟩ := actual_phase_amplitude_jets p x ρ hx hρ φ ψ (hφ 0 hzero) (hψ 0 hzero) htrace
  have hsub : Metric.closedBall (0:ℂ) ρ ⊆ Metric.closedBall 0 (2*ρ) := Metric.closedBall_subset_closedBall (by linarith)
  have hj (F : ℂ → ℂ) (f : ℝ → ℝ) (m : ℕ)
      (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 (2*ρ)))
      (hFb : ∀ z : ℂ, ‖z‖ ≤ 2*ρ → ‖F z‖ ≤ A*x)
      (hj : WP.coeff F m=((((euler^[m]) f) x:ℝ):ℂ)/(m.factorial:ℂ)) :
      |((euler^[m]) f) x| ≤ A*(m.factorial:ℝ)*x/ρ^m := by
    have hc := coeff_norm_le_circle_bound F ρ (A*x) hρ (hF.mono hsub).differentiableOn
      (fun z hz => hFb z (by
        have he : ‖z‖=ρ := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
        linarith)) m
    rw [hj,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast] at hc
    have hfpos : (0:ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have he := (div_le_iff₀ hfpos).mp hc
    convert! he using 1
    ring
  refine ⟨disk_zero_jet_bounds ρ (A*x) hρ (mul_pos hA hx.1).le φ ψ hφ hψ hb hφ0 hφ1 hψ0,?_,?_⟩
  · intro m hm
    exact hj φ extractionS m hφ (fun z hz =>
      (le_add_of_nonneg_right (norm_nonneg (ψ z))).trans (hb z hz)) (hφj m hm)
  · intro m hm
    exact hj ψ (fun t => Real.log (extractionB p t)) m hψ (fun z hz =>
      (le_add_of_nonneg_left (norm_nonneg (φ z))).trans (hb z hz)) (hψj m hm)

end WP.V5.Stage1.NormalizedRadius
