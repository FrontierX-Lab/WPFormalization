import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiResidualBall
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiReflectTail

/-! Global square integrability by the holomorphic expansion at infinity. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {H : ℂ → ℂ} {u : ↥𝔻₀ ≃ₜ ↥𝔻₀}
    (hu : ∀ z : ↥𝔻₀, H z.val = (u z).val) (h₀ : H 0 = 0)

private theorem splice {f : ℂ → ℂ} {R : ℝ}
    (hp : MemLp f 2 (volume.restrict (closedBall 0 R)))
    (hq : MemLp f 2 (volume.restrict {z | R < ‖z‖})) :
    MemLp f 2 volume := by
  rw [show {z : ℂ | R < ‖z‖} = (closedBall 0 R)ᶜ by
    ext; simp] at hq
  rw [← Measure.restrict_add_restrict_compl (μ := volume)
    (measurableSet_closedBall (x := (0 : ℂ)) (ε := R))]
  exact (memLp_two_iff_integrable_sq_norm (hp.aestronglyMeasurable.add_measure
    hq.aestronglyMeasurable)).mpr
    (((memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp).add_measure
      ((memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq))

include h₀ in
theorem residual_outer (ha : AnalyticAt ℂ H 0) (hd : deriv H 0 ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ MemLp (dz (residual H)) 2 (volume.restrict {z | R < ‖z‖}) ∧
      MemLp (dbar (residual H)) 2 (volume.restrict {z | R < ‖z‖}) := by
  obtain ⟨g, hg, he⟩ := analytic_reflection H ha h₀ hd
  apply tail_energy hg
  filter_upwards [he, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) zero_lt_one),
    self_mem_nhdsWithin] with z hz hk hn
  have hn' : z ≠ 0 := hn
  have ht : 1 < ‖z⁻¹‖ := by
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hn')]
    exact mem_ball_zero_iff.mp hk
  rw [residual, double, ite_eq_right ht.not_gt, show turn z⁻¹ = conj z by simp [turn]]
  exact hz

include hu h₀ in
theorem residual_energy (h : ∀ z ∈ 𝔻₀, ContDiffAt ℝ 1 H z)
    {μ : Coeff} (hn : ‖μ‖ < 1 / 2)
    (he : ∀ᵐ z, z ∈ 𝔻₀ → dbar H z = μ z * dz H z)
    (ha : AnalyticAt ℂ H 0) (hd : deriv H 0 ≠ 0) :
    MemLp (dz (residual H)) 2 volume ∧ MemLp (dbar (residual H)) 2 volume := by
  obtain ⟨R, hR, h₁, h₂⟩ := residual_outer h₀ ha hd
  obtain ⟨ha', hb'⟩ := residual_inner hu h₀ h hn he hR
  exact ⟨splice ha' h₁, splice hb' h₂⟩

end WP.Analysis.PlanarRegularity.Beltrami
