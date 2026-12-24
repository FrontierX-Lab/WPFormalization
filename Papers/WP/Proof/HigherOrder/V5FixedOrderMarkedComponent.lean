import Papers.WP.Proof.HigherOrder.CanonicalExpansionStatement

/-! Fixed-order marked component from already proved finite-order control.
This intentionally needs no new all-order v5 G1 producer: K precedes every
constant, and a finite coefficient-prefix bound absorbs the old order weights. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set

theorem fixed_order_marked_component (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) (K : ℕ) :
    ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      (∀ g : ℕ, H ≤ (complexity g p : ℝ) → ∀ Y ∈ Ico (0:ℝ) y₀,
        |Real.pi*markedF P g p (XR Y)/markedModel g p Y-
          ∑ j ∈ Finset.range (K+1), markedCoefficient P p j Y/(complexity g p : ℝ)^j| ≤
          C/(complexity g p : ℝ)^(K+1) ∧
        |Real.log (Real.pi*markedF P g p (XR Y)/markedModel g p Y)-
          ∑ j ∈ Finset.range (K+1), logarithmicMarkedCoefficient P p j Y/
            (complexity g p : ℝ)^j| ≤ C/(complexity g p : ℝ)^(K+1)) ∧
      (∃ (Ω : Set ℂ) (aC LC : ℕ → ℂ → ℂ), IsOpen Ω ∧
        (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω) ∧
        (∀ j : ℕ, j ≤ K → AnalyticOnNhd ℂ (aC j) Ω ∧ AnalyticOnNhd ℂ (LC j) Ω) ∧
        (∀ j : ℕ, j ≤ K → ∀ Y ∈ Icc (0:ℝ) y₀,
          aC j Y = (logarithmicMarkedCoefficient P p j Y : ℂ) ∧
          LC j Y = (markedCoefficient P p j Y : ℂ)) ∧
        (∀ j : ℕ, j ≤ K → ∀ z ∈ Ω, ‖aC j z‖+‖LC j z‖ ≤ C)) := by
  obtain ⟨C, B, c, H, hC, hB, hc, hH, hpair, hrel, hlog, _hopt⟩ :=
    WP.HigherOrder.full_expansion P p hp
  let D0 : ℝ := C * B^(K+1) * ((K+1).factorial : ℝ)^2
  let D1 : ℝ := ∑ j ∈ Finset.range (K+1), C * B^j * (j.factorial : ℝ)^2
  let D := D0 + D1
  let H' := max H (max 1 (((K : ℝ)/c)^2))
  have hD0 : 0 < D0 := by dsimp [D0]; positivity
  have hD1 : 0 ≤ D1 := Finset.sum_nonneg (fun j _ => by positivity)
  have hD : 0 < D := hD0.trans_le (le_add_of_nonneg_right hD1)
  have hH' : 0 < H' := hH.trans_le (le_max_left _ _)
  refine ⟨D, H', hD, hH', ?_, ?_⟩
  · intro g hg Y hY
    let h : ℝ := complexity g p
    have hh : 0 < h := hH'.trans_le hg
    have hgH : H ≤ h := (le_max_left _ _).trans hg
    have hscale : ((K : ℝ)/c)^2 ≤ h :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hg)
    have hsqrt : (K : ℝ)/c ≤ Real.sqrt h :=
      (Real.le_sqrt (div_nonneg (Nat.cast_nonneg _) hc.le) hh.le).mpr hscale
    have hK : (K : ℝ) ≤ c * Real.sqrt h := by
      have he := (div_le_iff₀ hc).mp hsqrt
      simpa only [mul_comm] using he
    have hm : D0/h^(K+1) ≤ D/h^(K+1) := div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hD1) (pow_nonneg hh.le _)
    exact ⟨(hrel g K hgH hK Y hY).trans hm, (hlog g K hgH hK Y hY).trans hm⟩
  · obtain ⟨Ω, aC, LC, hΩ, hcover, hhol, hrest, hbound⟩ := hpair
    refine ⟨Ω, aC, LC, hΩ, hcover, (fun j _ => hhol j), (fun j _ Y hY => hrest j Y hY), ?_⟩
    intro j hj z hz
    have hm : C * B^j * (j.factorial : ℝ)^2 ≤ D1 :=
      Finset.single_le_sum (f := fun i : ℕ => C * B^i * (i.factorial : ℝ)^2)
        (fun i _ => by positivity) (Finset.mem_range.mpr (show j < K+1 by omega))
    exact (hbound j z hz).trans (hm.trans (le_add_of_nonneg_left hD0.le))

end WP.HigherOrder.V5
