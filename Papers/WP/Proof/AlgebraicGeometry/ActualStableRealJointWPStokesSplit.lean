import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesExact

/-! Split the local annular integral into its principal, exact and error terms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

local notation "P₀" => Physical.Liouville.Puncture.profile
local notation "A" n:max => annulus ((n : ℝ) + 1)
local notation "U" => ball (0 : ℂ) 1

variable {β e : Ω} {r c : ℝ} {f : ℂ → ℝ}

theorem local_int (m : ℕ)
    (h : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → ContinuousAt β z) :
    IntegrableOn (exterior (A m) β) (ball (0 : ℂ) r) := by
  have ha : 0 < (m : ℝ) + 1 := by positivity
  have hc : ContinuousOn (exterior (A m) β) (closedBall (0 : ℂ) r) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hn : z = 0
    · subst z
      exact continuousAt_const.congr
        (exterior_constant (c := 0) (annulus_zero ha) β).symm
    have he (v : ℂ) : ContinuousAt (fun y => β y v) z :=
      (h z hz hn).clm_apply continuousAt_const
    have hs := annulus_smooth ha
    exact ((smooth_dir hs 1).continuous.continuousAt.mul (he Complex.I)).sub
      ((smooth_dir hs Complex.I).continuous.continuousAt.mul (he 1))
  exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem error_period (hr : 0 < r) (hu : r ≤ 1)
    (he : Tendsto (fun z => e z (Complex.I * z)) (𝓝[≠] (0 : ℂ)) (𝓝 0)) :
    Tendsto (fun m : ℕ => ∫ z in ball (0 : ℂ) r, exterior (A m) e z) atTop (𝓝 0) := by
  apply (radial_error hr hu he).congr'
  filter_upwards with m
  apply integral_congr_ae
  have hn : ∀ᵐ z : ℂ, z ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hn] with z hz
  exact (radial_exterior _ e hz).symm

theorem split_period (hr : 0 < r) (hu : r ≤ 1)
    (h : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → ContinuousAt e z ∧
      ContDiffAt ℝ ∞ f z ∧ β z = (c / (2 * π)) • angular z + fderiv ℝ f z + e z) :
    ∀ᶠ m : ℕ in atTop, (∫ z in ball (0 : ℂ) r, exterior (A m) β z) =
      c + ∫ z in ball (0 : ℂ) r, exterior (A m) e z := by
  have hf := fun z hz hn => (h z hz hn).2.1
  filter_upwards [radial_local hr hu, exact_eventually hr
    (fun z hz => hf z (ball_subset_closedBall hz))] with m hm he
  have hv := local_int (r := r) (β := e) m (fun z hz hn => (h z hz hn).1)
  have hd := local_int (r := r) (β := fderiv ℝ f) m fun z hz hn =>
    ((hf z hz hn).fderiv_right (m := ∞) (by simp)).continuousAt
  have hk := ((radial_int m).mono_set (ball_subset_ball hu)).mul_const (c / (2 * π))
  calc
    _ = ∫ z in ball (0 : ℂ) r, radial m z * (c / (2 * π)) +
        exterior (A m) (fderiv ℝ f) z + exterior (A m) e z := by
      apply integral_congr_ae
      have hn : ∀ᵐ z : ℂ, z ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hn] with z hz hn'
      rw [radial_exterior _ β hn', radial_exterior _ _ hn', radial_exterior _ _ hn',
        (h z (ball_subset_closedBall hz) hn').2.2]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        angular_tangent hn', radial]
      ring
    _ = _ := by
      have hd' : IntegrableOn (fun z => radial m z * (c / (2 * π)) +
          exterior (A m) (fderiv ℝ f) z) (ball (0 : ℂ) r) := hk.add hd
      rw [integral_add hd' hv, integral_add hk hd, he, add_zero, integral_mul_const, hm,
        mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
