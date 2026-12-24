import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveSpectralPointLimit
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Local kernel diagonal convergence follows from the square norms of
the original scalar spectral rows and their pairwise differences. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

/-- Exact positive quadratic kernels give the pointwise spectral
diagonal when their normalized local cross pairings converge. -/
theorem positive_kernel_diagonal_of_spectral_row_limits
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (a : ℕ→Z→ℂ) (ha : ∀ n, MemLp (a n) 2 μ) (b : Z→ℂ)
    (hB : ∀ᵐ z ∂μ, Tendsto (fun n => a n z) atTop (𝓝 (b z)))
    (P : ℕ→ℕ→ℝ) (k : ℝ)
    (hP : Tendsto (fun p : ℕ×ℕ => P p.1 p.2) atTop (𝓝 k))
    (hSelf : ∀ n, ‖(ha n).toLp (a n)‖^2=P n n)
    (hDiff : ∀ n m, dist ((ha n).toLp (a n)) ((ha m).toLp (a m)) ^ 2 =
      P n n-P n m-P m n+P m m) :
    MemLp b 2 μ ∧ (∫ z, ‖b z‖^2 ∂μ)=k := by
  have hP₀ : Tendsto (fun n => P n n) atTop (𝓝 k) := hP.comp tendsto_atTop_diagonal
  have hLeft : Tendsto (fun p : ℕ×ℕ => p.1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun n => ⟨(n,0),?_⟩)
    exact fun _ hp => hp.1
  have hRight : Tendsto (fun p : ℕ×ℕ => p.2) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun n => ⟨(0,n),?_⟩)
    exact fun _ hp => hp.2
  have hSwap : Tendsto (fun p : ℕ×ℕ => (p.2,p.1)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr (fun p => ⟨(p.2,p.1),?_⟩)
    exact fun _ hp => ⟨hp.2,hp.1⟩
  have hQuad := (((hP₀.comp hLeft).sub hP).sub (hP.comp hSwap)).add (hP₀.comp hRight)
  have hQuad₀ : Tendsto (fun p : ℕ×ℕ =>
      dist ((ha p.1).toLp (a p.1)) ((ha p.2).toLp (a p.2))^2) atTop (𝓝 0) := by
    have hZ : k-k-k+k=0 := by ring
    rw [hZ] at hQuad
    refine hQuad.congr' (Eventually.of_forall ?_)
    exact fun p => (hDiff p.1 p.2).symm
  have hC : CauchySeq (fun n => (ha n).toLp (a n)) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have hLim := Real.continuous_sqrt.continuousAt.tendsto.comp hQuad₀
    rw [Real.sqrt_zero] at hLim
    apply hLim.congr'
    exact Eventually.of_forall fun p => Real.sqrt_sq (dist_nonneg (x := (ha p.1).toLp (a p.1)))
  obtain ⟨hMem,hLim⟩ := memLp_limit_of_cauchy_spectral_rows μ a ha b hC hB
  rw [show (fun n => ‖(ha n).toLp (a n)‖^2)=(fun n => P n n) from funext hSelf] at hLim
  exact ⟨hMem,tendsto_nhds_unique hLim hP₀⟩

end WP.V5.Stage1.RegularizedHeat
