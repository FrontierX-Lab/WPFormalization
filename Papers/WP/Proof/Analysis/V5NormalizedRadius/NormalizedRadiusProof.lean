import Papers.WP.Proof.Analysis.V5NormalizedRadius.GlobalSeparateDisks
import Papers.WP.Proof.Analysis.V5NormalizedRadius.DiskCauchyBounds
import Papers.WP.Proof.Analysis.V5NormalizedRadius.ScalarRadiusGeometry
import Papers.WP.Proof.Analysis.V5NormalizedRadius.NegativeRadiusPowers

/-! Full literal CE2/CE4 normalized-radius theorem. Actual separate physical
traces, factor-two Cauchy disk, global variance geometry, and scalar negative
powers retain all quantifiers and constants of the registered statement. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius
open WP WP.Analysis Set Filter
open scoped Topology

theorem normalized_radius_proved (p : ℕ) (_hp : 1 ≤ p) :
    ∃ c₀ c C : ℝ, 0 < c₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ x ∈ Ioo (0:ℝ) xCritical,
      let ρ := c₀*min 1 (1-x/xCritical)
      (∃ φ ψ : ℂ → ℂ,
        AnalyticOnNhd ℂ φ (Metric.closedBall 0 ρ) ∧
        AnalyticOnNhd ℂ ψ (Metric.closedBall 0 ρ) ∧
        (∀ s : ℝ, |s| ≤ ρ →
          φ s = ((extractionS (x*Real.exp s)-extractionS x-Psi x*s:ℝ):ℂ) ∧
          ψ s = ((Real.log (extractionB p (x*Real.exp s))-Real.log (extractionB p x):ℝ):ℂ)) ∧
        (∀ z : ℂ, ‖z‖ ≤ ρ → ‖φ z‖+‖ψ z‖ ≤ C*x) ∧
        (∀ h : ℝ, 1 ≤ h →
          let k := h*Psi x
          let M := min h k
          let σ := Real.sqrt (h*euler Psi x)
          c*Real.sqrt M ≤ σ*ρ ∧
          c*σ^2 ≤ h*x/ρ^2 ∧ h*x/ρ^2 ≤ C*σ^2 ∧
          (∀ w : ℂ, ‖w‖ ≤ σ*ρ → h*‖φ (w/σ)‖ ≤ C*‖w‖^2 ∧
            ‖ψ (w/σ)‖ ≤ C*‖w‖))) ∧
      (∀ m : ℕ, 2 ≤ m →
        |((euler^[m]) extractionS) x| ≤ C*(m.factorial:ℝ)*x/ρ^m) ∧
      (∀ m : ℕ, 1 ≤ m →
        |((euler^[m]) (fun t => Real.log (extractionB p t))) x| ≤ C*(m.factorial:ℝ)*x/ρ^m) ∧
      (∀ h : ℝ, 1 ≤ h →
        let M := min h (h*Psi x)
        let σ := Real.sqrt (h*euler Psi x)
        (∀ m : ℕ, 3 ≤ m →
          h*|((euler^[m]) extractionS) x|/σ^m ≤
            C*(m.factorial:ℝ)*Real.rpow (σ*ρ) (2-(m:ℝ)) ∧
          C*(m.factorial:ℝ)*Real.rpow (σ*ρ) (2-(m:ℝ)) ≤
            C*(m.factorial:ℝ)*Real.rpow c (2-(m:ℝ))*Real.rpow M (1-(m:ℝ)/2)) ∧
        (∀ m : ℕ, 1 ≤ m →
          |((euler^[m]) (fun t => Real.log (extractionB p t))) x|/σ^m ≤
            C*(m.factorial:ℝ)/(σ*ρ)^m ∧
          C*(m.factorial:ℝ)/(σ*ρ)^m ≤
            C*(m.factorial:ℝ)/c^m*Real.rpow M (-(m:ℝ)/2))) := by

  obtain ⟨c₀,A,hc₀,hA,hdisks⟩ := global_separate_disks p
  obtain ⟨c,D,Q,hc,hD,hQ,hgeometry⟩ := scalar_radius_geometry c₀ hc₀
  let C : ℝ := A+D+A*D+A*Q+A*xCritical+1
  have hAD : 0 < A*D := mul_pos hA hD
  have hAQ : 0 < A*Q := mul_pos hA hQ
  have hAx : 0 < A*xCritical := mul_pos hA critical_x_pos
  have hC : 0 < C := by dsimp only [C];linarith only [hA,hD,hAD,hAQ,hAx]
  have hAC : A ≤ C := by dsimp only [C];linarith only [hD,hAD,hAQ,hAx]
  have hDC : D ≤ C := by dsimp only [C];linarith only [hA,hAD,hAQ,hAx]
  have hADC : A*D ≤ C := by dsimp only [C];linarith only [hA,hD,hAQ,hAx]
  have hAQC : A*Q ≤ C := by dsimp only [C];linarith only [hA,hD,hAD,hAx]
  have hAxC : A*xCritical ≤ C := by dsimp only [C];linarith only [hA,hD,hAD,hAQ]
  refine ⟨c₀,c,C,hc₀,hc,hC,?_⟩
  intro x hx
  dsimp only
  let ρ : ℝ := c₀*min 1 (1-x/xCritical)
  have hρ : 0 < ρ := mul_pos hc₀ (lt_min zero_lt_one (critical_gap_pos x hx.2))
  obtain ⟨φ,ψ,hφ,hψ,htrace,hbound⟩ := hdisks x hx
  have hsmalltrace : ∀ s : ℝ, |s| ≤ ρ →
      φ s=((extractionS (x*Real.exp s)-extractionS x-Psi x*s:ℝ):ℂ) ∧
      ψ s=((Real.log (extractionB p (x*Real.exp s))-Real.log (extractionB p x):ℝ):ℂ) :=
    fun s hs => htrace s (by change |s| ≤ 2*ρ;linarith only [hs,hρ])
  obtain ⟨hpoints,hSjets,hBjets⟩ := actual_disk_euler_bounds p x ρ A hx hρ hA φ ψ hφ hψ hsmalltrace hbound
  have hsub : Metric.closedBall (0:ℂ) ρ ⊆ Metric.closedBall 0 (2*ρ) := Metric.closedBall_subset_closedBall (by linarith only [hρ])
  refine ⟨⟨φ,ψ,hφ.mono hsub,hψ.mono hsub,hsmalltrace,?_,?_⟩,?_,?_,?_⟩
  · intro z hz
    exact (hbound z (by change ‖z‖ ≤ 2*ρ;linarith only [hz,hρ])).trans
      (mul_le_mul_of_nonneg_right hAC hx.1.le)
  · intro h hh
    let M : ℝ := min h (h*Psi x)
    let σ : ℝ := Real.sqrt (h*euler Psi x)
    obtain ⟨_,_,hσ,hl,hlow,hup,hratio,hxratio⟩ := hgeometry x hx h hh
    have hhpos : 0 < h := by linarith only [hh]
    refine ⟨hl,hlow,hup.trans (mul_le_mul_of_nonneg_right hDC (sq_nonneg σ)),?_⟩
    intro w hw
    have hz : ‖w/(σ:ℂ)‖ ≤ ρ := by
      rw [norm_div,Complex.norm_of_nonneg hσ.le]
      exact (div_le_iff₀ hσ).mpr (by nlinarith only [hw])
    obtain ⟨hφw,hψw⟩ := hpoints _ hz
    have hn : ‖w/(σ:ℂ)‖=‖w‖/σ := by rw [norm_div,Complex.norm_of_nonneg hσ.le]
    constructor
    · calc
        h*‖φ (w/(σ:ℂ))‖ ≤ h*(A*x*‖w/(σ:ℂ)‖^2/ρ^2) := mul_le_mul_of_nonneg_left hφw hhpos.le
        _ = A*(h*x/(σ*ρ)^2)*‖w‖^2 := by rw [hn];field_simp
        _ ≤ A*D*‖w‖^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hA.le) (sq_nonneg _)
        _ ≤ C*‖w‖^2 := mul_le_mul_of_nonneg_right hADC (sq_nonneg _)
    · calc
        ‖ψ (w/(σ:ℂ))‖ ≤ A*x*‖w/(σ:ℂ)‖/ρ := hψw
        _ = A*(x/(σ*ρ))*‖w‖ := by rw [hn];ring
        _ ≤ A*Q*‖w‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxratio hA.le) (norm_nonneg _)
        _ ≤ C*‖w‖ := mul_le_mul_of_nonneg_right hAQC (norm_nonneg _)
  · intro m hm
    exact (hSjets m hm).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC (Nat.cast_nonneg _)) hx.1.le) (pow_nonneg hρ.le _))
  · intro m hm
    exact (hBjets m hm).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC (Nat.cast_nonneg _)) hx.1.le) (pow_nonneg hρ.le _))
  · intro h hh
    let M : ℝ := min h (h*Psi x)
    let σ : ℝ := Real.sqrt (h*euler Psi x)
    obtain ⟨_,hM,hσ,hl,_,_,hratio,_⟩ := hgeometry x hx h hh
    have hhpos : 0 < h := by linarith only [hh]
    have hR : 0 < σ*ρ := mul_pos hσ hρ
    have hfac (m : ℕ) : (0:ℝ) ≤ m.factorial := Nat.cast_nonneg _
    refine ⟨?_,?_⟩
    · intro m hm
      have hpow : Real.rpow (σ*ρ) (2-(m:ℝ))=(σ*ρ)^2/(σ*ρ)^m := by
        rw [Real.rpow_eq_pow,Real.rpow_sub hR,Real.rpow_two,Real.rpow_natCast]
      refine ⟨?_,?_⟩
      · calc
          h*|((euler^[m]) extractionS) x|/σ^m ≤ h*(A*(m.factorial:ℝ)*x/ρ^m)/σ^m :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hSjets m (by omega)) hhpos.le) (pow_nonneg hσ.le _)
          _ = A*(m.factorial:ℝ)*(h*x/(σ*ρ)^2)*Real.rpow (σ*ρ) (2-(m:ℝ)) := by
            rw [hpow]
            exact normalized_phase_scaling_identity (A*(m.factorial:ℝ)) x h σ ρ hσ.ne' hρ.ne' m
          _ ≤ A*(m.factorial:ℝ)*D*Real.rpow (σ*ρ) (2-(m:ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (mul_nonneg hA.le (hfac m))) (Real.rpow_nonneg hR.le _)
          _ = A*D*(m.factorial:ℝ)*Real.rpow (σ*ρ) (2-(m:ℝ)) := by ring
          _ ≤ C*(m.factorial:ℝ)*Real.rpow (σ*ρ) (2-(m:ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hADC (hfac m)) (Real.rpow_nonneg hR.le _)
      · have he := mul_le_mul_of_nonneg_left (phase_radius_power_bound c M (σ*ρ) hc hM hR hl m hm)
          (mul_nonneg hC.le (hfac m))
        simpa only [mul_assoc] using he
    · intro m hm
      refine ⟨?_,?_⟩
      · calc
          |((euler^[m]) (fun t => Real.log (extractionB p t))) x|/σ^m ≤ (A*(m.factorial:ℝ)*x/ρ^m)/σ^m :=
            div_le_div_of_nonneg_right (hBjets m hm) (pow_nonneg hσ.le _)
          _ = A*x*(m.factorial:ℝ)/(σ*ρ)^m := by rw [mul_pow];ring
          _ ≤ C*(m.factorial:ℝ)/(σ*ρ)^m := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx.2.le hA.le).trans hAxC) (hfac m)) (pow_nonneg hR.le _)
      · have he := mul_le_mul_of_nonneg_left (amplitude_radius_power_bound c M (σ*ρ) hc hM hR hl m)
          (mul_nonneg hC.le (hfac m))
        convert! he using 1 <;> ring

end WP.V5.Stage1.NormalizedRadius

#print axioms WP.V5.Stage1.NormalizedRadius.normalized_radius_proved
