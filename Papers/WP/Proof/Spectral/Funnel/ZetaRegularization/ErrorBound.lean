import Papers.WP.Proof.Spectral.Funnel.ZetaRegularization.Zeros
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.MetricSpace.Thickening

/-! The actual regularized error has its source uniform compact bound,
derived by Cauchy's estimate on a slightly larger compact. No error-bound
or sup-finiteness input field is introduced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ZetaRegularization
open WP WP.External WP.V5.Spectral ModelZeta PinchingProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open Set Complex Filter Metric

section Slices
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc)
    (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
include D F hZ


theorem actual_regularized_error_uniform_compact_of_slices :
    ∀ S : ℝ, 0 < S → ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane (1 / 2) →
      ∃ M : ℝ, 0 < M ∧ ∀ s : Waist, s.val ≤ S → ∀ z ∈ K,
        ‖regularizedError (Z s) s.val z‖ ≤ M := by
  have hA := source_regularized_zeta_analytic_zero_free_of_slices D F Z hZ
  have hB := source_regularized_zeta_pinching_of_slices D F Z hZ
  intro S hS K hK hKU
  obtain ⟨r, hr, hth⟩ := hK.exists_cthickening_subset_open (rightHalfPlane_isOpen (1 / 2)) hKU
  obtain ⟨c, C, hc, hcC, hb⟩ := hB S hS (cthickening r K) hK.cthickening hth
  have hC : 0 < C := hc.trans_le hcC
  refine ⟨C / (r * c), div_pos hC (mul_pos hr hc), ?_⟩
  intro s hs z hz
  have hball : closedBall z r ⊆ rightHalfPlane (1 / 2) := by
    intro q hq
    exact hth (mem_cthickening_of_dist_le q z r K hz (mem_closedBall.mp hq))
  have hder : ‖deriv (regularizedZeta (Z s) s.val) z‖ ≤ C / r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      ((hA s).1.differentiableOn.diffContOnCl_ball hball)
    intro q hq
    exact (hb s hs q (mem_cthickening_of_dist_le q z r K hz (mem_sphere.mp hq).le)).2
  have hlow := (hb s hs z (self_subset_cthickening K hz)).1
  change ‖logDeriv (regularizedZeta (Z s) s.val) z‖ ≤ _
  rw [logDeriv_apply, norm_div]
  calc
    _ ≤ (C / r) / ‖regularizedZeta (Z s) s.val z‖ :=
      div_le_div_of_nonneg_right hder (norm_nonneg _)
    _ ≤ (C / r) / c := div_le_div_of_nonneg_left (div_nonneg hC.le hr.le) hc hlow
    _ = _ := by ring

end Slices

section Compatibility
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
  (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
include G H A Bsrc Wsrc Dsrc F hZ

theorem actual_regularized_error_uniform_compact :
    ∀ S : ℝ, 0 < S → ∀ K : Set ℂ, IsCompact K → K ⊆ rightHalfPlane (1 / 2) →
      ∃ M : ℝ, 0 < M ∧ ∀ s : Waist, s.val ≤ S → ∀ z ∈ K,
        ‖regularizedError (Z s) s.val z‖ ≤ M :=
  actual_regularized_error_uniform_compact_of_slices Dsrc.slices F Z hZ

end Compatibility

end WP.V5.Spectral.ZetaRegularization
