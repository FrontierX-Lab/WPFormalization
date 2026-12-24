import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspBranch

/-! Every genuine exponential cusp gives local upper-half-plane lifts off its centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Spectral.FilledWeightCocycle Function.Periodic
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open scoped UpperHalfPlane
variable {d : ℕ} {a b Q : ℂ → ℂ} {z : ℂ} {t : ℝ}

theorem q_branch (hp : 0 < t) (hd : AnalyticAt ℂ Q z) (hu : Q z ≠ 0)
    (ht : ‖Q z‖ < 1) (hn : deriv Q z ≠ 0) :
    ∃ a, PullMetric (cuspLog Q z) a z ∧
      ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ a w ∧ 0 < (a w).im ∧ qParam t (a w) = Q w := by
  let u := invQParam t (Q z)
  have hy : 0 < u.im := im_invQParam_pos_of_norm_lt_one hp ht hu
  have he : qParam t u = Q z := qParam_right_inv hp.ne' hu
  obtain ⟨r, hr, hu', hj⟩ := exists_analytic_q_inverse t hp.ne' u
  rw [he] at hr hu' hj
  let a := r ∘ Q
  have ha : AnalyticAt ℂ a z := hr.comp hd
  have hp' : 0 < (a z).im := by
    rw [show a z = u from hu']
    exact hy
  have hq : qParam t ∘ a =ᶠ[𝓝 z] Q := hd.continuousAt.eventually hj
  have hh : deriv a z ≠ 0 := by
    intro h
    apply hn
    rw [← hq.deriv_eq, deriv_comp z (q_derivative t (a z)).differentiableAt
      ha.differentiableAt, h, mul_zero]
  refine ⟨a, q_pull hp ha.differentiableAt hp' hh hq.symm, ?_⟩
  filter_upwards [ha.eventually_analyticAt, hq, ha.continuousAt.eventually
    ((isOpen_lt continuous_const Complex.continuous_im).eventually_mem hp')] with w hw heq hy'
  exact ⟨hw.differentiableAt, hy', heq⟩

theorem q_branch_frame (P : SL₂) (hp : 0 < t) (hd : AnalyticAt ℂ Q z) (hu : Q z ≠ 0)
    (ht : ‖Q z‖ < 1) (hn : deriv Q z ≠ 0) :
    ∃ b, PullMetric (cuspLog Q z) b z ∧ ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ b w ∧
      0 < (b w).im ∧ ∃ u : ℍ, qParam t u = Q w ∧ b w = ↑(P • u) := by
  obtain ⟨a, ha, h⟩ := q_branch hp hd hu ht hn
  refine ⟨mobiusComplex P ∘ a, mobius_pull P ha, ?_⟩
  filter_upwards [h] with w hw
  obtain ⟨hf, hy, he⟩ := hw
  let u : ℍ := ⟨a w, hy⟩
  have hu' : mobiusComplex P (a w) = ↑(P • u) := by
    rw [mobiusComplex, UpperHalfPlane.ofComplex_apply_of_im_pos hy]
  refine ⟨(mobius_derivative P hy).1.comp _ hf, ?_, u, he, hu'⟩
  rw [Function.comp_apply, hu']
  exact (P • u).im_pos

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
