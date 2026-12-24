import Papers.WP.Proof.Spectral.OperatorFormCore.FriedrichsSpectrum

/-! The variational and actual spectral minima of the same Friedrichs
operator, derived from the norm of the mass inclusion. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.OperatorFormCore

open Set
open scoped Topology ENNReal
open WP.V5.Task2.CriticalMoving.PartialSpectral

universe u v
variable {D : Type u} {H : Type v}
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a contractive inclusion of a closed form Hilbert space,
`‖u‖²-‖j u‖²` is its form energy. -/
def inclusionRayleigh (j : D →L[ℂ] H) : ℝ≥0∞ :=
  ⨅ (x : D) (_ : j x ≠ 0), ENNReal.ofReal (‖x‖^2 - ‖j x‖^2) / ENNReal.ofReal (‖j x‖^2)

omit [CompleteSpace D] [CompleteSpace H] in
private theorem exists_mass_ne_zero [Nontrivial H] (j : D →L[ℂ] H) (hDense : DenseRange j) :
    ∃ x, j x ≠ 0 := by
  obtain ⟨b,hb⟩ := exists_ne (0 : H)
  obtain ⟨_,⟨x,rfl⟩,hDist⟩ := Metric.mem_closure_iff.mp (hDense b) ‖b‖ (norm_pos_iff.mpr hb)
  refine ⟨x,fun hx => ?_⟩
  rw [hx,dist_zero_right] at hDist
  exact (lt_irrefl _ hDist)

private theorem inclusionRayleigh_eq_norm [Nontrivial H] (j : D →L[ℂ] H)
    (hDense : DenseRange j) (hContr : ‖j‖ ≤ 1) :
    inclusionRayleigh j = ENNReal.ofReal ((‖j‖^2)⁻¹ - 1) := by
  obtain ⟨x,hx⟩ := exists_mass_ne_zero j hDense
  have hjPos : 0 < ‖j‖ := norm_pos_iff.mpr (fun h => hx (congrArg (fun j : D →L[ℂ] H => j x) h))
  have hjSq : 0 < ‖j‖^2 := sq_pos_of_pos hjPos
  have hJ (u : D) : ‖j u‖ ≤ ‖u‖ :=
    (j.le_opNorm u).trans (by simpa using mul_le_mul_of_nonneg_right hContr (norm_nonneg u))
  have hEnergy (u : D) : 0 ≤ ‖u‖^2 - ‖j u‖^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hJ u) 2)
  have hPos (u : D) (hu : j u ≠ 0) : 0 < ‖j u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hQ (u : D) (hu : j u ≠ 0) :
      inclusionRayleigh j ≤ ENNReal.ofReal ((‖u‖^2 - ‖j u‖^2) / ‖j u‖^2) := by
    rw [ENNReal.ofReal_div_of_pos (hPos u hu)]
    exact iInf_le_of_le u (iInf_le _ hu)
  have hFin : inclusionRayleigh j ≠ ⊤ := ((hQ x hx).trans_lt ENNReal.ofReal_lt_top).ne
  apply le_antisymm
  · let B := (inclusionRayleigh j).toReal
    have hB : 0 ≤ B := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hFin]
    apply ENNReal.ofReal_le_ofReal
    let t := 1+B
    have ht : 0 < t := by dsimp [t]; linarith
    have hSquare (u : D) : t * ‖j u‖^2 ≤ ‖u‖^2 := by
      by_cases hz : j u = 0
      · rw [hz,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]
        exact sq_nonneg _
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hQ u hz)
      rw [ENNReal.toReal_ofReal (div_nonneg (hEnergy u) (hPos u hz).le)] at h
      have he := (le_div_iff₀ (hPos u hz)).mp h
      change B * ‖j u‖^2 ≤ ‖u‖^2 - ‖j u‖^2 at he
      dsimp only [t]
      linarith
    have hS : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hj : ‖j‖ ≤ (Real.sqrt t)⁻¹ := by
      apply j.opNorm_le_bound (inv_nonneg.mpr hS.le)
      intro u
      rw [← div_eq_inv_mul, le_div_iff₀ hS, mul_comm]
      have hSq : (√t * ‖j u‖)^2 ≤ ‖u‖^2 := by rw [mul_pow,Real.sq_sqrt ht.le]; exact hSquare u
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hSq
    have hjsq := pow_le_pow_left₀ (norm_nonneg j) hj 2
    rw [inv_pow, Real.sq_sqrt ht.le] at hjsq
    have hOne := mul_le_mul_of_nonneg_right hjsq ht.le
    rw [inv_mul_cancel₀ ht.ne'] at hOne
    have hT : t ≤ (‖j‖^2)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hjSq).2 (by rwa [mul_comm])
    dsimp only [t] at hT
    change B ≤ (‖j‖^2)⁻¹ - 1
    linarith
  · refine le_iInf fun u => le_iInf fun hu => ?_
    rw [← ENNReal.ofReal_div_of_pos (hPos u hu)]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (hPos u hu)).2
    have hm := pow_le_pow_left₀ (norm_nonneg _) (j.le_opNorm u) 2
    rw [mul_pow] at hm
    have hMult : (‖j‖^2)⁻¹ * ‖j u‖^2 ≤ ‖u‖^2 := by
      calc
        _ ≤ (‖j‖^2)⁻¹ * (‖j‖^2 * ‖u‖^2) := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hjSq.le)
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hjSq.ne',one_mul]
    linarith

/-- For the same actual represented operator and form, the Rayleigh
infimum is the infimum of its genuine real resolvent spectrum. -/
theorem inclusionOperator_rayleigh_eq_spectrumBottom [Nontrivial H] (j : D →L[ℂ] H)
    (hInj : Function.Injective j) (hDense : DenseRange j) (hContr : ‖j‖ ≤ 1) :
    inclusionRayleigh j = ENNReal.ofReal (sInf (realSpectrum (inclusionOperator j hInj hDense))) := by
  rw [inclusionRayleigh_eq_norm j hDense hContr,
    (inclusionOperator_isLeast_realSpectrum j hInj hDense).csInf_eq, inclusionResolvent_norm]

end WP.V5.Spectral.OperatorFormCore
