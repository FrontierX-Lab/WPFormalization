import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPChosenLift

/-! On a fixed fibre no common choice of logarithm or of lifted representatives is needed. -/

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

theorem fibre_density (a b : ℂ → ℂ) {r s : ℝ} (ha : PullMetric r a z)
    (hb : PullMetric s b z) {Γ : Set SL₂} (hc : Γ.Countable)
    (hw : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ a w ∧ DifferentiableAt ℂ b w ∧
      0 < (b w).im ∧ ∃ P ∈ Γ, a w = mobiusComplex P (b w)) :
    r = s := by
  let _ := hc.to_subtype
  have he : ∃ P : Γ, a =ᶠ[𝓝 z] mobiusComplex P.val ∘ b := by
    apply countable_germ
    filter_upwards [hw] with w h
    obtain ⟨hf, hg, hy, P, hp, ho⟩ := h
    exact ⟨hf, fun A => (mobius_derivative A.val hy).1.comp _ hg, ⟨P, hp⟩, ho⟩
  obtain ⟨P, hp⟩ := he
  have hn := metric_covariance (t := id) P.val ha hb (hasDerivAt_id _) hp
  rw [map_one, mul_one] at hn
  exact Real.exp_injective hn

theorem mobius_pull (P : SL₂) {r : ℝ} (h : PullMetric r a z) :
    PullMetric r (mobiusComplex P ∘ a) z := by
  obtain ⟨hd, he⟩ := mobius_derivative P h.1
  have ht : 0 < (mobiusComplex P (a z)).im :=
    (P • UpperHalfPlane.ofComplex (a z) : ℍ).im_pos
  refine ⟨ht, hd.comp _ h.2.1, ?_⟩
  have hg := h.1
  have hm : (mobiusComplex P (a z)).im ^ 2 =
      Complex.normSq (deriv (mobiusComplex P) (a z)) * (a z).im ^ 2 := by
    field_simp at he
    linarith
  rw [Function.comp_apply, hm, deriv_comp z hd h.2.1, Complex.normSq_mul, ← h.2.2]
  ring

theorem q_pull (hp : 0 < t) (hd : DifferentiableAt ℂ a z)
    (hy : 0 < (a z).im) (hn : deriv a z ≠ 0) (he : Q =ᶠ[𝓝 z] qParam t ∘ a) :
    PullMetric (cuspLog Q z) a z := by
  refine ⟨hy, hd, ?_⟩
  rw [cusp_density hp hd hy hn he, chartDensity, Complex.log_re,
    Real.exp_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    two_mul (Real.log ‖deriv a z‖), two_mul (Real.log (a z).im), Real.exp_add,
    Real.exp_add, Real.exp_log (norm_pos_iff.mpr hn),
    Real.exp_log hy, Complex.normSq_eq_norm_sq]
  field_simp

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
