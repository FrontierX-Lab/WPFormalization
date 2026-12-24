import Papers.WP.Proof.Spectral.Funnel.WaistBorel.Borel
import Papers.WP.Proof.Spectral.Funnel.CompactAnalytic.ComplexOriented

/-! Exact absolutely convergent identification, on the original infinite-area
funnel and ALL oriented primitives and positive repetitions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelLaplace
open MeasureTheory Set Real
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelWaistBorel WP.V5.Spectral.FunnelCompact
open WP.Geometry.ActualOrientedPrimitive

/-- Literal physical Laplace test in the original orbital normalization. -/
def laplaceTest (z : ℂ) (u : ℝ) : ℂ := Complex.exp (-((z-1/2)*(u:ℂ)))

theorem actual_dirichlet_eq_original_orbital (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    actualDirichletSeries s z = complexOrbital (laplaceTest z) s.val := by
  let _ := WP.V5.Spectral.FunnelPingPongProof.twoParabolicSLGroup_free _
    (WP.V5.Spectral.FunnelPingPongProof.source_waist_parameter_gt_two s.val s.property)
  have hsum := (actual_complex_dirichlet_absolutely_convergent s z hz).of_norm
  calc
    _ = ∑'a : Primitive (actualFunnelGroup s),∑'n : ℕ,actualComplexDirichletTerm z s (a,n) :=
      hsum.tsum_prod
    _ = ∑'a : Primitive (actualFunnelGroup s),∑'n : ℕ,
        orientedRepetition (actualFunnelGroup s) (laplaceTest z) a n := by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro n
      rw [actual_complex_term_eq_orbital_laplace]
      dsimp [orientedRepetition,laplaceTest]
      push_cast
      ring
    _ = _ := by
      dsimp only [complexOrbital]
      rw [dite_eq_left s.property]

theorem original_orbital_norm_le_absolute_mass (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    ‖complexOrbital (laplaceTest z) s.val‖ ≤
      ∑'p : Primitive (actualFunnelGroup s) × ℕ, ‖actualComplexDirichletTerm z s p‖ := by
  rw [← actual_dirichlet_eq_original_orbital s z hz]
  exact norm_tsum_le_tsum_norm (actual_complex_dirichlet_absolutely_convergent s z hz)

theorem original_laplace_orbital_joint_measurable :
    Measurable (fun p : ℂ×ℝ => complexOrbital (laplaceTest p.1) p.2) :=
  joint_laplace_orbital_measurable

theorem original_laplace_orbital_measurable (z : ℂ) :
    Measurable (complexOrbital (laplaceTest z)) := by
  apply complex_orbital_measurable
  unfold laplaceTest
  fun_prop

/-- Uniform compact-waist norm bound of THE SAME original orbital series. -/
theorem original_orbital_compact_log_bound (S a : ℝ) (hS : 0 < S) (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ S → ∀ z : ℂ, a ≤ z.re →
      ‖complexOrbital (laplaceTest z) s‖ ≤ C*(1+|log s|) := by
  obtain ⟨C,hC,hb⟩ := actual_complex_compact_log_bound S a hS ha
  refine ⟨C,hC,?_⟩
  intro s hs hsS z hz
  exact (original_orbital_norm_le_absolute_mass ⟨s,hs⟩ z (ha.trans_le hz)).trans
    (hb ⟨s,hs⟩ hsS z hz).2

theorem original_orbital_long_waist_bound (a : ℝ) (ha : 1 < a) :
    ∃ t S C : ℝ, 1/2 < t ∧ t < a ∧ 0 < S ∧ 0 < C ∧
      ∀ s : ℝ, 0 < s → S ≤ s → ∀ z : ℂ, a ≤ z.re →
        ‖complexOrbital (laplaceTest z) s‖ ≤ C * exp (-t*s) := by
  obtain ⟨t,S,C,ht,hta,hS,hC,hb⟩ := actual_complex_long_waist_bound a (by linarith)
  refine ⟨t,S,C,ht,hta,hS,hC,?_⟩
  intro s hs hSs z hz
  exact (original_orbital_norm_le_absolute_mass ⟨s,hs⟩ z (ha.trans_le hz)).trans
    (hb ⟨s,hs⟩ hSs z hz).2
end WP.V5.Spectral.FunnelLaplace
