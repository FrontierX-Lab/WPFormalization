import Papers.WP.Proof.Analysis.CoefficientSubstitution

/-! Coefficient extraction for analytic solutions of the implicit inverse equation. -/

noncomputable section

open Filter
open scoped Topology

namespace WP.Analysis

/-- Lagrange–Bürmann extraction for an analytic solution germ of the inverse germ equation with an
arbitrary analytic test. -/
theorem lagrange_burmann_coeff_succ {φ Y ψ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 ≠ 0)
    (hY : AnalyticAt ℂ Y 0) (hY0 : Y 0 = 0)
    (hEq : ∀ᶠ z : ℂ in 𝓝 0, Y z = z * φ (Y z))
    (hψ : AnalyticAt ℂ ψ 0) (n : ℕ) :
    (n.succ : ℂ) * WP.coeff (ψ ∘ Y) n.succ =
      WP.coeff (fun w => deriv ψ w * φ w ^ n.succ) n := by
  let q := dslope Y 0
  have hq : AnalyticAt ℂ q 0 := by
    obtain ⟨p, hp⟩ := hY
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  have hYφ : AnalyticAt ℂ (φ ∘ Y) 0 := by
    have h : AnalyticAt ℂ φ (Y 0) := by simpa only [hY0] using hφ
    exact h.comp hY
  have hq0 : q 0 = φ 0 := by
    have hProduct : HasDerivAt (fun z => z * (φ ∘ Y) z) (φ 0) 0 := by
      have h := (hasDerivAt_id (0 : ℂ)).mul hYφ.differentiableAt.hasDerivAt
      have hFun : (id * (φ ∘ Y)) = (fun z : ℂ => z * (φ ∘ Y) z) := rfl
      rw [hFun] at h
      simpa only [id_eq, one_mul, zero_mul, add_zero, Function.comp_apply, hY0] using h
    have he : (fun z => z * (φ ∘ Y) z) =ᶠ[𝓝 0] Y := hEq.mono fun _ h => h.symm
    have hd := he.deriv_eq
    rw [hProduct.deriv] at hd
    simpa only [q, dslope_same, zero_mul, one_mul, add_zero, Function.comp_apply, hY0]
      using hd.symm
  have hFactor (z : ℂ) : z * q z = Y z := by
    simpa only [q, sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hY0 z
  have hqNear : ∀ᶠ z : ℂ in 𝓝 0, q z = φ (Y z) := by
    filter_upwards [hEq] with z hz
    by_cases hzero : z = 0
    · subst z
      rw [hq0, hY0]
    · exact mul_left_cancel₀ hzero ((hFactor z).trans hz)
  have hqNe : q 0 ≠ 0 := by rwa [hq0]
  have hNonzero : ∀ᶠ z : ℂ in 𝓝 0, q z ≠ 0 :=
    hq.continuousAt.eventually (eventually_ne_nhds hqNe)
  let F : ℂ → ℂ := fun w => deriv ψ w * φ w ^ n.succ
  have hF : AnalyticAt ℂ F 0 := hψ.deriv.mul (hφ.pow n.succ)
  have hYlim : Tendsto Y (𝓝 0) (𝓝 0) := by
    simpa only [hY0] using hY.continuousAt.tendsto
  have hTransport :
      (fun z => F (z * q z) * (q z + z * deriv q z) / q z ^ n.succ)
        =ᶠ[𝓝 0] deriv (ψ ∘ Y) := by
    filter_upwards [hqNear, hNonzero, hq.eventually_analyticAt,
        hYlim.eventually hψ.eventually_analyticAt] with z hs hn hqz hψz
    have hDerY : HasDerivAt Y (q z + z * deriv q z) z := by
      have hp := (hasDerivAt_id z).mul hqz.differentiableAt.hasDerivAt
      have hf : ((id : ℂ → ℂ) * q) = Y := funext hFactor
      rw [hf] at hp
      simpa only [one_mul, id_eq] using hp
    rw [hFactor, (hψz.differentiableAt.hasDerivAt.comp z hDerY).deriv]
    dsimp only [F]
    rw [← hs]
    calc
      _ = (q z ^ n.succ * (deriv ψ (Y z) * (q z + z * deriv q z))) /
          q z ^ n.succ := by ring
      _ = _ := mul_div_cancel_left₀ _ (pow_ne_zero _ hn)
  have hSub := coeff_analytic_coordinate_substitution F q hF hq hqNe n
  have hTC := congrArg (PowerSeries.coeff n) (taylor_congr hTransport)
  simp only [taylor_coeff] at hSub hTC
  rw [hTC] at hSub
  have hd : WP.coeff (deriv (ψ ∘ Y)) n =
      (n.succ : ℂ) * WP.coeff (ψ ∘ Y) n.succ := by
    simpa only [taylor_coeff, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm] using
      congrArg (PowerSeries.coeff n) (taylor_deriv (f := ψ ∘ Y))
  exact hd.symm.trans hSub

end WP.Analysis
end
