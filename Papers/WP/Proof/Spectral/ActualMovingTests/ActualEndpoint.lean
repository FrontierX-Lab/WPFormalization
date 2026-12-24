import Papers.WP.Proof.Spectral.ActualMovingTests.AnalyticCoordinateExtension
import Papers.WP.Proof.Spectral.ActualMovingTests.LawfulTests
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving
open scoped _root_.Topology

lemma imaginaryValue_even (b : HuangMultiplier) : Function.Even b.imaginaryValue := by
  intro t
  unfold HuangMultiplier.imaginaryValue
  congr 1
  funext u
  rw [neg_mul,Real.cosh_neg]

/-- The entire even Fourier series gives a smooth extension of the original
coordinate. It agrees with the original coordinate on the nonnegative axis. -/
lemma coordinate_smooth_extension (b : HuangMultiplier) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (⊤:ℕ∞) g ∧ ∀ t : ℝ, 0≤t → g t=coordinate b t := by
  obtain ⟨g,hg,heq⟩ := coordinate_analytic_extension b
  exact ⟨g,contDiff_iff_contDiffAt.mpr (fun t => (hg t (mem_univ _)).contDiffAt),heq⟩

/-- Positivity of the smooth extension at zero is OWN, obtained from the
actual positive-axis lower bound and continuity of its derivative. This is
NOT an ambient derivative claim about literal F at zero. -/
lemma coordinate_extension_derivative_zero (b : HuangMultiplier) (g : ℝ → ℝ)
    (hg : ContDiff ℝ (⊤:ℕ∞) g) (heq : ∀ t : ℝ, 0≤t → g t=coordinate b t) :
    (∫ u, b.h u*u^2)/2≤deriv g 0 ∧ 0<deriv g 0 := by
  have hlim : Tendsto (deriv g) (𝓝[>] (0:ℝ)) (𝓝 (deriv g 0)) :=
    ((hg.continuous_deriv (by simp)).continuousAt).continuousWithinAt
  have hle : (∫ u, b.h u*u^2)/2≤deriv g 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htp : 0<t := ht
    have he : g =ᶠ[𝓝 t] coordinate b := by
      filter_upwards [Ioi_mem_nhds htp] with y hy
      exact heq y (show 0≤y from le_of_lt hy)
    rw [he.deriv_eq]
    exact (coordinate_derivative_lower_bound b htp).1
  exact ⟨hle,(half_pos (second_moment_pos b)).trans_le hle⟩

/-- Actual globalJ is smooth WITHIN the closed range, including the right
endpoint germ at 1. At 1 the local inverse comes from the analytic extension
of the actual Fourier coordinate. -/
lemma globalInverseCoordinate_contDiffOn_closed (b : HuangMultiplier) :
    ContDiffOn ℝ (⊤:ℕ∞) (globalInverseCoordinate b) (Ici 1) := by
  intro x hx
  by_cases hp : 1<x
  · exact (((globalInverseCoordinate_contDiffOn b) x hp).contDiffAt
      (Ioi_mem_nhds hp)).contDiffWithinAt
  · have hx1 : x=1 := le_antisymm (le_of_not_gt hp) hx
    subst x
    obtain ⟨g,hg,heq⟩ := coordinate_smooth_extension b
    have hg0 : g 0=1 := by simpa only [coordinate_zero] using heq 0 (by norm_num)
    have hd0 : HasDerivAt g (deriv g 0) 0 := (hg.differentiable (by simp) 0).hasDerivAt
    have hpos := (coordinate_extension_derivative_zero b g hg heq).2
    have hfd := hd0.hasFDerivAt_equiv hpos.ne'
    have hsm : ContDiffAt ℝ (⊤:ℕ∞) g 0 := hg.contDiffAt
    have hn : (↑(⊤:ℕ∞):WithTop ℕ∞)≠0 := by simp
    let e : OpenPartialHomeomorph ℝ ℝ := hsm.toOpenPartialHomeomorph g hfd hn
    have he0 : (0:ℝ)∈e.source := hsm.mem_toOpenPartialHomeomorph_source hfd hn
    have hel : ContDiffAt ℝ (⊤:ℕ∞) e.symm 1 := by
      have hi := hsm.to_localInverse hfd hn
      change ContDiffAt ℝ (⊤:ℕ∞) e.symm (g 0) at hi
      simpa only [hg0] using hi
    have hJcont : Tendsto (globalInverseCoordinate b) (𝓝[Ici 1] 1) (𝓝 (0:ℝ)) := by
      simpa only [ContinuousWithinAt,globalInverseCoordinate_one] using
        (globalInverseCoordinate_continuousOn b 1 (by simp))
    have hmem : ∀ᶠ y in 𝓝[Ici 1] 1, globalInverseCoordinate b y ∈ e.source :=
      hJcont (e.open_source.mem_nhds he0)
    have hevent : globalInverseCoordinate b =ᶠ[𝓝[Ici 1] 1] e.symm := by
      filter_upwards [hmem,self_mem_nhdsWithin] with y hy hys
      have hj := globalInverseCoordinate_spec b (show 1≤y from hys)
      have hgy : g (globalInverseCoordinate b y)=y := (heq _ hj.1).trans hj.2
      have hh := e.left_inv hy
      change e.symm (g (globalInverseCoordinate b y))=globalInverseCoordinate b y at hh
      rw [hgy] at hh
      exact hh.symm
    exact hel.contDiffWithinAt.congr_of_eventuallyEq_of_mem hevent (by simp)

#print axioms imaginaryValue_even
#print axioms coordinate_smooth_extension
#print axioms coordinate_extension_derivative_zero
#print axioms globalInverseCoordinate_contDiffOn_closed
end WP.V5.Spectral.ActualMovingTests
