import Math.Analysis.WeakElliptic.WeakTestsToSobolev
import Math.Analysis.WeakElliptic.WeakSmoothEquation

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Metric Set
open scoped ContDiff Laplacian Topology

namespace WP.Analysis.WeakElliptic

/-- Local square-integrability on compact subsets suffices in the same
open set on which the original compact tests give the distribution equation. -/
theorem local_smooth_representative_of_locallyL2_forced_weak_tests
    {U : Set ℂ} {f V F₀ : ℂ → ℂ} (hU : IsOpen U)
    (hV : ContDiffOn ℝ ∞ V U) (hF₀ : ContDiffOn ℝ ∞ F₀ U)
    (hLocal : ∀ K : Set ℂ, IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K))
    (hTest : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, Δ φ z * f z) = (∫ z, φ z * V z * f z) + ∫ z, φ z * F₀ z)
    (z : ℂ) (hz : z ∈ U) :
    ∃ r > 0, ball z r ⊆ U ∧ ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧
      g =ᵐ[volume.restrict (ball z r)] f ∧ EqOn (Δ g) (V * g + F₀) (ball z r) := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU z hz
  let K := closedBall z (R / 2)
  let W := ball z (R / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ U := (closedBall_subset_ball (half_lt_self hR)).trans hRU
  have hWK : W ⊆ K := ball_subset_closedBall
  have hF : MemLp (K.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hK.isClosed.measurableSet).2 (hLocal K hK hKU)
  let F := hF.toLp (K.indicator f)
  have hEq (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφW : tsupport φ ⊆ W) : (∫ w, Δ φ w * F w) = (∫ w, φ w * V w * F w) + ∫ w, φ w * F₀ w := by
    have hφK := hφW.trans hWK
    have hL (w : ℂ) (hw : w ∉ K) : Δ φ w = 0 := by
      have he : φ =ᶠ[𝓝 w] (0 : ℂ → ℂ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hw (hφK h))] with x hx
        exact image_eq_zero_of_notMem_tsupport hx
      rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds]
      change Δ (fun _ : ℂ => (0 : ℂ)) w = 0
      rw [InnerProductSpace.laplacian_const (E := ℂ) (c := (0 : ℂ))]
      rfl
    calc
      _ = ∫ w, Δ φ w * f w := by
        apply integral_congr_ae
        filter_upwards [hF.coeFn_toLp] with w hw
        change F w = _ at hw
        rw [hw]
        by_cases hk : w ∈ K
        · rw [indicator_of_mem hk]
        · rw [hL w hk, zero_mul, zero_mul]
      _ = (∫ w, φ w * V w * f w) + ∫ w, φ w * F₀ w := hTest φ hφ hφc (hφK.trans hKU)
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hF.coeFn_toLp] with w hw
        change F w = _ at hw
        rw [hw]
        by_cases hk : w ∈ K
        · rw [indicator_of_mem hk]
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hk (hφK h))]
          simp
  have hVW := hV.mono (hWK.trans hKU)
  obtain ⟨r, hr, hBW, g, hg, hAe⟩ := local_smooth_representative_of_forced_weak_tests
    F isOpen_ball hVW (hF₀.mono (hWK.trans hKU)) hEq z (mem_ball_self (half_pos hR))
  refine ⟨r, hr, hBW.trans (hWK.trans hKU), g, hg, ?_, ?_⟩
  · apply hAe.trans
    filter_upwards [ae_restrict_of_ae hF.coeFn_toLp, ae_restrict_mem (μ := volume) isOpen_ball.measurableSet] with w hFw hw
    exact hFw.trans (indicator_of_mem (hWK (hBW hw)) _)
  · exact smooth_satisfies_forced_weak_equation isOpen_ball (hVW.mono hBW)
      (hF₀.mono (hBW.trans (hWK.trans hKU))) hg hAe
      (fun φ hφ hφc hφB => hEq φ hφ hφc (hφB.trans hBW))

/-- Local square-integrability on compact subsets suffices in the same
open set on which the original compact tests give the distribution equation. -/
theorem local_smooth_representative_of_locallyL2_weak_tests
    {U : Set ℂ} {f V : ℂ → ℂ} (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U)
    (hLocal : ∀ K : Set ℂ, IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K))
    (hTest : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, Δ φ z * f z) = ∫ z, φ z * V z * f z)
    (z : ℂ) (hz : z ∈ U) :
    ∃ r > 0, ball z r ⊆ U ∧ ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧
      g =ᵐ[volume.restrict (ball z r)] f ∧ EqOn (Δ g) (V * g) (ball z r) := by
  simpa using local_smooth_representative_of_locallyL2_forced_weak_tests hU hV (F₀ := 0)
    contDiffOn_const hLocal (fun φ hφ hφc hφU => by simpa using hTest φ hφ hφc hφU) z hz

/-- Two locally square-integrable functions related by the compact weak
Laplacian tests give a continuous representative of the first function. -/
theorem local_continuous_representative_of_locallyL2_weak_tests
    {U : Set ℂ} {f F : ℂ → ℂ} (hU : IsOpen U)
    (hLocal : ∀ K : Set ℂ, IsCompact K → K ⊆ U → MemLp f 2 (volume.restrict K))
    (hForce : ∀ K : Set ℂ, IsCompact K → K ⊆ U → MemLp F 2 (volume.restrict K))
    (hTest : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, Δ φ z * f z) = ∫ z, φ z * F z)
    (z : ℂ) (hz : z ∈ U) :
    ∃ r>0, ball z r ⊆ U ∧ ∃ g : ℂ → ℂ, Continuous g ∧
      g =ᵐ[volume.restrict (ball z r)] f := by
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU z hz
  let K := closedBall z (R/2)
  let V := ball z (R/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ U := (closedBall_subset_ball (half_lt_self hR)).trans hRU
  have hVK : V ⊆ K := ball_subset_closedBall
  have hP : MemLp (K.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hK.isClosed.measurableSet).mpr (hLocal K hK hKU)
  have hQ : MemLp (K.indicator F) 2 volume :=
    (memLp_indicator_iff_restrict hK.isClosed.measurableSet).mpr (hForce K hK hKU)
  let P := hP.toLp (K.indicator f)
  let Q := hQ.toLp (K.indicator F)
  have hEq (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφV : tsupport φ ⊆ V) : (∫ x, Δ φ x * P x) = ∫ x, φ x * Q x := by
    have hφK := hφV.trans hVK
    have hΔ (x : ℂ) (hx : x ∉ K) : Δ φ x = 0 := by
      have he : φ =ᶠ[𝓝 x] (0 : ℂ → ℂ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hx (hφK h))] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds]
      change Δ (fun _ : ℂ => (0 : ℂ)) x = 0
      rw [InnerProductSpace.laplacian_const (E := ℂ) (c := (0 : ℂ))]
      rfl
    calc
      _ = ∫ x, Δ φ x * f x := by
        apply integral_congr_ae
        filter_upwards [hP.coeFn_toLp] with x hx
        change P x = _ at hx
        rw [hx]
        by_cases hX : x ∈ K
        · rw [indicator_of_mem hX]
        · rw [hΔ x hX,zero_mul,zero_mul]
      _ = ∫ x, φ x * F x := hTest φ hφ hφc (hφK.trans hKU)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hQ.coeFn_toLp] with x hx
        change Q x = _ at hx
        rw [hx]
        by_cases hX : x ∈ K
        · rw [indicator_of_mem hX]
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hX (hφK h)),zero_mul,zero_mul]
  obtain ⟨r,hr,hBV,g,hg,hG⟩ := local_continuous_representative_of_L2_cutoff_equation P Q isOpen_ball
    (L2_cutoff_equation_of_weak_tests P Q hEq) z (mem_ball_self (half_pos hR))
  refine ⟨r,hr,hBV.trans (hVK.trans hKU),g,hg,hG.trans ?_⟩
  filter_upwards [ae_restrict_of_ae hP.coeFn_toLp,ae_restrict_mem (μ := volume) isOpen_ball.measurableSet]
    with w hw hwB
  exact hw.trans (indicator_of_mem (hVK (hBV hwB)) _)

end WP.Analysis.WeakElliptic
