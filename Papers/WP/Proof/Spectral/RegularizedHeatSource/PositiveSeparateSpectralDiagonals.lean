import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveKernelDiagonal

/-! The actual point and continuous spectral rows can use their own
reference measures while sharing the positive local kernel diagonal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

private theorem cauchySeq_of_energy_bound {E : Type*} [MetricSpace E]
    (u : ℕ→E) (Q : ℕ×ℕ→ℝ) (hQ : Tendsto Q atTop (𝓝 0))
    (hU : ∀ p, dist (u p.1) (u p.2)^2≤Q p) : CauchySeq u := by
  have hT : Tendsto (fun p : ℕ×ℕ => dist (u p.1) (u p.2)^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hQ
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hU)
  have hL := Real.continuous_sqrt.continuousAt.tendsto.comp hT
  rw [Real.sqrt_zero] at hL
  exact cauchySeq_iff_tendsto_dist_atTop_0.mpr
    (hL.congr' (Eventually.of_forall fun _ => Real.sqrt_sq dist_nonneg))

/-- Recover simultaneously the exact point and continuous positive
diagonals from the shared local quadratic kernel. -/
theorem positive_kernel_diagonal_of_two_spectral_row_limits
    {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] (μ : Measure Z) (ν : Measure W)
    (a : ℕ→Z→ℂ) (ha : ∀ n, MemLp (a n) 2 μ) (b : Z→ℂ)
    (c : ℕ→W→ℂ) (hc : ∀ n, MemLp (c n) 2 ν) (d : W→ℂ)
    (hB : ∀ᵐ z ∂μ, Tendsto (fun n => a n z) atTop (𝓝 (b z)))
    (hD : ∀ᵐ w ∂ν, Tendsto (fun n => c n w) atTop (𝓝 (d w)))
    (P : ℕ→ℕ→ℝ) (k : ℝ)
    (hP : Tendsto (fun p : ℕ×ℕ => P p.1 p.2) atTop (𝓝 k))
    (hSelf : ∀ n, ‖(ha n).toLp (a n)‖^2+‖(hc n).toLp (c n)‖^2=P n n)
    (hDiff : ∀ n m, dist ((ha n).toLp (a n)) ((ha m).toLp (a m)) ^ 2+
      dist ((hc n).toLp (c n)) ((hc m).toLp (c m)) ^ 2 = P n n-P n m-P m n+P m m) :
    MemLp b 2 μ ∧ MemLp d 2 ν ∧ (∫ z, ‖b z‖^2 ∂μ)+(∫ w, ‖d w‖^2 ∂ν)=k := by
  have hP₀ : Tendsto (fun n => P n n) atTop (𝓝 k) := hP.comp tendsto_atTop_diagonal
  have hLeft : Tendsto (fun p : ℕ×ℕ => p.1) atTop atTop := by
    exact tendsto_atTop_atTop.mpr (fun n => ⟨(n,0),fun _ hp => hp.1⟩)
  have hRight : Tendsto (fun p : ℕ×ℕ => p.2) atTop atTop := by
    exact tendsto_atTop_atTop.mpr (fun n => ⟨(0,n),fun _ hp => hp.2⟩)
  have hSwap : Tendsto (fun p : ℕ×ℕ => (p.2,p.1)) atTop atTop := by
    exact tendsto_atTop_atTop.mpr (fun p => ⟨(p.2,p.1),fun _ hp => ⟨hp.2,hp.1⟩⟩)
  have hQuad := (((hP₀.comp hLeft).sub hP).sub (hP.comp hSwap)).add (hP₀.comp hRight)
  have hQuad₀ : Tendsto (fun p : ℕ×ℕ =>
      dist ((ha p.1).toLp (a p.1)) ((ha p.2).toLp (a p.2))^2+
      dist ((hc p.1).toLp (c p.1)) ((hc p.2).toLp (c p.2))^2) atTop (𝓝 0) := by
    have hZ : k-k-k+k=0 := by ring
    rw [hZ] at hQuad
    exact hQuad.congr' (Eventually.of_forall fun p => (hDiff p.1 p.2).symm)
  obtain ⟨hMem,hLim⟩ := memLp_limit_of_cauchy_spectral_rows μ a ha b
    (cauchySeq_of_energy_bound _ _ hQuad₀ fun _ => le_add_of_nonneg_right (sq_nonneg _)) hB
  obtain ⟨hMem',hLim'⟩ := memLp_limit_of_cauchy_spectral_rows ν c hc d
    (cauchySeq_of_energy_bound _ _ hQuad₀ fun _ => le_add_of_nonneg_left (sq_nonneg _)) hD
  have hLimSum := hLim.add hLim'
  rw [show (fun n => ‖(ha n).toLp (a n)‖^2+‖(hc n).toLp (c n)‖^2)=(fun n => P n n) from
    funext hSelf] at hLimSum
  exact ⟨hMem,hMem',tendsto_nhds_unique hLimSum hP₀⟩

end WP.V5.Stage1.RegularizedHeat
