import Papers.WP.Proof.Spectral.Classical.ActualNodalComponentCutoff
import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.CompactGradientPair
import Papers.WP.Proof.Spectral.ActualLaplacian.QuotientSmoothCutoffs
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area

/-! Compactly supported approximants converge in actual L² to the nodal restriction. -/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The restriction of a smooth original section to a positive component is
a nonzero actual L² limit of compact smooth tests inside that component. -/
theorem actual_positive_component_L2_approximation
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (x : ActualPDE.Surface Γ) (hx : 0 < (u x).re) :
    let D := connectedComponentIn {p : ActualPDE.Surface Γ | 0 < (u p).re} x
    let v := D.indicator u
    ∃ hv : MemLp v 2 (ActualPDE.surfaceArea Γ),
      hv.toLp v ≠ 0 ∧
      ∃ (w : ℕ → ActualPDE.Surface Γ → ℂ)
        (hw : ∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (w n)),
        (∀ n, HasCompactSupport (w n) ∧ tsupport (w n) ⊆ D) ∧
        Tendsto (fun n => (hw n).2.toLp (w n)) atTop (𝓝 (hv.toLp v)) := by
  classical
  intro D v
  let μ := ActualPDE.surfaceArea Γ
  let U : Set (ActualPDE.Surface Γ) := {p | 0 < (u p).re}
  have huCont := actual_complex_surface_continuous Γ u (hu.1.of_le (by simp))
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp huCont)
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  have hD : IsOpen D := hU.connectedComponentIn
  have hDU : D ⊆ U := connectedComponentIn_subset U x
  have hv : MemLp v 2 μ := hu.2.indicator hD.measurableSet
  have hvNZ : hv.toLp v ≠ 0 := by
    intro hz
    have hV := hv.coeFn_toLp
    rw [hz] at hV
    have hAE : ∀ᵐ p ∂μ, p ∉ D := by
      filter_upwards [Lp.coeFn_zero (α := ActualPDE.Surface Γ) (E := ℂ) (p := 2) (μ := μ), hV]
        with p hp hVp hpD
      have hpos : 0 < (u p).re := hDU hpD
      have hzero : u p = 0 := by
        simpa only [v, Set.indicator_of_mem hpD, Pi.zero_apply] using hVp.symm.trans hp
      rw [hzero, Complex.zero_re] at hpos
      exact (lt_irrefl _ hpos)
    exact (hD.measure_ne_zero μ ⟨x, mem_connectedComponentIn hx⟩) (by simpa using (ae_iff.mp hAE))
  obtain ⟨_, _, χ, hχ⟩ := ActualOperator.exists_actual_smooth_cutoffs Γ
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let F (n : ℕ) (z : ℂ) : ℂ :=
    (Real.smoothTransition ((z.re - ε n) / ε n) : ℂ) * z
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) := by
    apply ContDiff.mul _ contDiff_id
    exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((Complex.reCLM.contDiff.sub contDiff_const).div_const _))
  have hF₀ (n : ℕ) (z : ℂ) (hz : z.re ≤ ε n) : F n z = 0 := by
    rw [show F n z = _ * z from rfl,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (hε n).le),
      Complex.ofReal_zero, zero_mul]
  let w (n : ℕ) (p : ActualPDE.Surface Γ) : ℂ :=
    if p ∈ D then (χ n p : ℂ) * F n (u p) else 0
  have hW (n : ℕ) :
      ActualPDE.IsSmoothSquareIntegrable Γ (w n) ∧ HasCompactSupport (w n) ∧ tsupport (w n) ⊆ D :=
    actual_positive_component_compact_cutoff Γ u (fun p => (χ n p : ℂ)) hu.1
      (hχ n).2.2.1 ((hχ n).1.comp_left Complex.ofReal_zero) x hx (ε n) (hε n) (F n) (hF n) (hF₀ n)
  let hWL (n : ℕ) := (hW n).1.2
  refine ⟨hv, hvNZ, w, fun n => (hW n).1, fun n => (hW n).2, ?_⟩
  have hEventually (p : ActualPDE.Surface Γ) : ∀ᶠ n in atTop, w n p = v p := by
    by_cases hp : p ∈ D
    · have hp₀ : 0 < (u p).re := hDU hp
      have hε₀ : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      filter_upwards [(hχ 0).2.2.2.2 p, hε₀.eventually (gt_mem_nhds hp₀)] with n hn hlt
      have hOne : 1 ≤ ((u p).re - ε n) / ε n :=
        (le_div_iff₀ (hε n)).mpr (by linarith only [hlt])
      simp [w, hp, hn, F, Real.smoothTransition.one_of_one_le hOne, v]
    · exact Eventually.of_forall fun n => by simp [w, hp, v]
  have hBound (n : ℕ) (p : ActualPDE.Surface Γ) : ‖w n p‖ ≤ ‖u p‖ := by
    by_cases hp : p ∈ D
    · rw [show w n p = (χ n p : ℂ) * F n (u p) from ite_eq_left hp, norm_mul]
      have hFbound : ‖F n (u p)‖ ≤ ‖u p‖ := by
        rw [show F n (u p) = _ * u p from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.smoothTransition.nonneg _)]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (norm_nonneg (u p))
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((hχ n).2.1 p).1]
      have hMul : χ n p * ‖F n (u p)‖ ≤ 1 * ‖F n (u p)‖ :=
        mul_le_mul_of_nonneg_right ((hχ n).2.1 p).2 (norm_nonneg _)
      have hMul' : χ n p * ‖F n (u p)‖ ≤ ‖F n (u p)‖ := by
        simpa only [one_mul] using hMul
      exact hMul'.trans hFbound
    · simp [w,hp]
  let dom (p : ActualPDE.Surface Γ) := 4 * ‖u p‖ ^ 2
  have hDom : Integrable dom μ :=
    ((memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2).const_mul 4
  have hE : Tendsto (fun n => ∫ p, ‖w n p - v p‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hZero : (∫ _ : ActualPDE.Surface Γ, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
    rw [← hZero]
    apply tendsto_integral_of_dominated_convergence dom
      (fun n => ((hWL n).aestronglyMeasurable.sub hv.aestronglyMeasurable).norm.pow 2) hDom
    · intro n
      apply ae_of_all
      intro p
      have hvB : ‖v p‖ ≤ ‖u p‖ := by
        by_cases hp : p ∈ D <;> simp [v,hp]
      have hTri := (norm_sub_le (w n p) (v p)).trans (add_le_add (hBound n p) hvB)
      change ‖‖w n p - v p‖ ^ 2‖ ≤ dom p
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc
        ‖w n p - v p‖ ^ 2 ≤ (‖u p‖ + ‖u p‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hTri 2
        _ = dom p := by dsimp [dom]; ring
    · exact ae_of_all _ fun p => tendsto_const_nhds.congr'
        ((hEventually p).mono fun n hn => by simp [hn])
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hNormEq (n : ℕ) : ‖(hWL n).toLp (w n) - hv.toLp v‖ =
      Real.sqrt (∫ p, ‖w n p - v p‖ ^ 2 ∂μ) := by
    change _ = Real.sqrt (∫ p, ‖(w n - v) p‖ ^ 2 ∂ActualPDE.surfaceArea Γ)
    rw [← MemLp.toLp_sub (hWL n) hv,
      ← ActualOperator.complexLp_norm_sq_eq_integral ((hWL n).sub hv)]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hS : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto
  have hC := hS.comp hE
  change Tendsto (fun n => Real.sqrt (∫ p, ‖w n p - v p‖ ^ 2 ∂μ)) atTop
    (𝓝 (Real.sqrt 0)) at hC
  simpa only [hNormEq, Real.sqrt_zero] using hC

end WP.V5.Spectral.Classical
