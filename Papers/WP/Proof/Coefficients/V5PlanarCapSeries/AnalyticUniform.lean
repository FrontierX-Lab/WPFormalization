import Papers.WP.Proof.Coefficients.V5PlanarCapSeries.Coefficients
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume.PlanarCap
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open scoped Topology

lemma cap_summable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (hL : 0≤L) (z : ℂ) (hz : ‖z‖≤xCritical) :
    Summable (fun j : ℕ => capTerm P G L j z) := by
  apply Summable.of_norm_bounded (cap_majorant_summable P L xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩)
  intro j
  exact cap_term_norm_bound P G L L xCritical ⟨hL,le_rfl⟩ Analysis.xCritical_pos_parameter.le j z hz

lemma cap_analytic (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (hL : 0≤L) :
    AnalyticOnNhd ℂ (planarCapSeries P G L) (Metric.ball 0 xCritical) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => ∑' j : ℕ,capTerm P G L j z) (Metric.ball 0 xCritical) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (cap_majorant_summable P L xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩)
      (fun j => by unfold capTerm;fun_prop) Metric.isOpen_ball
      (fun j z hz => cap_term_norm_bound P G L L xCritical ⟨hL,le_rfl⟩ Analysis.xCritical_pos_parameter.le j z
        (by apply le_of_lt;simpa only [Metric.mem_ball,dist_zero_right] using hz))
  have he : planarCapSeries P G L=(fun z : ℂ => ∑' j : ℕ,capTerm P G L j z) := funext (planarCapSeries_eq_tsum P G L)
  rw [he]
  exact hd.analyticOnNhd Metric.isOpen_ball

theorem planar_cap_series_uniform_proof (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (R L₀ : ℝ)
    (hR : R∈Ico (0:ℝ) xCritical) (_hL₀ : 0≤L₀) :
    ∀ ε : ℝ,0<ε → ∃ N : ℕ,∀ n : ℕ,N≤n →
      ∀ z : ℂ,‖z‖≤R → ∀ L∈Icc (0:ℝ) L₀,
        ‖(∑ j∈Finset.range n,
          (wpVolume G 0 (j+3) (fun i => if i.val=j+2 then L else 0):ℂ)*
            z^(j+2)/((2*(Real.pi:ℂ)^2)^j*((j+2).factorial:ℂ)))-planarCapSeries P G L z‖≤ε := by
  let S : Set (ℂ×ℝ) := {q | ‖q.1‖≤R ∧ q.2∈Icc (0:ℝ) L₀}
  have hu := tendstoUniformlyOn_tsum_nat (cap_majorant_summable P L₀ R ⟨hR.1,hR.2.le⟩)
    (s:=S) (f:=fun j (q:ℂ×ℝ) => capTerm P G q.2 j q.1)
    (fun j q hq => cap_term_norm_bound P G q.2 L₀ R hq.2 hR.1 j q.1 hq.1)
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hu) ε hε)
  refine ⟨N,?_⟩
  intro n hn z hz L hL
  have hh := hN n hn (z,L) ⟨hz,hL⟩
  rw [dist_eq_norm] at hh
  have ht (j : ℕ) :
      (wpVolume G 0 (j+3) (fun i => if i.val=j+2 then L else 0):ℂ)*
        z^(j+2)/((2*(Real.pi:ℂ)^2)^j*((j+2).factorial:ℂ))=capTerm P G L j z := by
    unfold capTerm capCoefficient capLengths
    push_cast
    ring
  simp_rw [ht,planarCapSeries_eq_tsum]
  simpa only [norm_sub_rev] using hh.le

end WP.V5.CoefficientsVolume.PlanarCap
