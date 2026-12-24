import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-!
# Bounds for finite Blaschke normalization

Removing the zeros of an entire function in a disk by the canonical
factors preserves its boundary norm and increases its norm at the center.
The zero-free analytic factor therefore inherits any boundary norm bound
through the maximum modulus principle.
-/

noncomputable section
namespace WP.Analysis
open Complex Metric Set MeromorphicOn

/-- A holomorphic function without boundary zeros has zero boundary divisor. -/
theorem divisor_sphere_eq_zero_of_entire_ne (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (R : ℝ) (hne : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0) :
    divisor f (sphere (0 : ℂ) R) = 0 := by
  ext z
  by_cases hz : z ∈ sphere (0 : ℂ) R
  · have hord : meromorphicOrderAt f z = 0 :=
      (hf.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hne z hz)
    rw [divisor_apply (fun z _ => (hf.analyticAt z).meromorphicAt) hz, hord]
    simp
  · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]

private theorem ecanonical_log_norm_eq (f g : ℂ → ℂ) (hf : Differentiable ℂ f)
    (R : ℝ) (hR : 0 < R) (D : ECanonicalDecomp f g R)
    (hne : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) (hfz : f z ≠ 0) :
    Real.log ‖g z‖ =
      (∑ᶠ a : ℂ, (divisor f (ball (0 : ℂ) R) a : ℝ) *
        Real.log ‖canonicalFactor R a z‖) + Real.log ‖f z‖ := by
  have hord : meromorphicOrderAt f z = 0 :=
    (hf.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfz
  have he := D.log_norm_eq hz hord hR
  simpa [divisor_sphere_eq_zero_of_entire_ne f hf R hne,
    (hf.analyticAt z).meromorphicTrailingCoeffAt_of_ne_zero hfz] using he

/-- Canonical removal of interior zeros preserves the boundary norm. -/
theorem ecanonicalDecomp_norm_sphere (f g : ℂ → ℂ) (hf : Differentiable ℂ f)
    (R : ℝ) (hR : 0 < R) (D : ECanonicalDecomp f g R)
    (hne : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0)
    (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : ‖g z‖ = ‖f z‖ := by
  have hzc : z ∈ closedBall (0 : ℂ) R := sphere_subset_closedBall hz
  have he := ecanonical_log_norm_eq f g hf R hR D hne z hzc (hne z hz)
  have hterms : (fun a : ℂ => (divisor f (ball (0 : ℂ) R) a : ℝ) *
      Real.log ‖canonicalFactor R a z‖) = fun _ => 0 := by
    funext a
    by_cases ha : divisor f (ball (0 : ℂ) R) a = 0
    · simp [ha]
    · have hab : a ∈ ball (0 : ℂ) R :=
        (divisor f (ball (0 : ℂ) R)).supportWithinDomain ha
      simp [norm_canonicalFactor_eval_circle_eq_one hab hz]
  rw [hterms] at he
  simp only [finsum_zero, zero_add] at he
  exact Real.log_injOn_pos (norm_pos_iff.mpr (D.ne_zero z hzc))
    (norm_pos_iff.mpr (hne z hz)) he

/-- At the origin, the norm of a canonical factor is the radius divided by the
norm of its pole. The identity uses the field's totalized division. -/
theorem norm_canonicalFactor_zero (R : ℝ) (hR : 0 < R) (a : ℂ) :
    ‖canonicalFactor R a 0‖ = R / ‖a‖ := by
  simp only [canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div, norm_pow,
    norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [pow_two, mul_div_mul_left _ _ hR.ne']

/-- Canonical removal of interior zeros cannot decrease the norm at the
nonzero center of the original entire function. -/
theorem ecanonicalDecomp_norm_center_le (f g : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) (R : ℝ) (hR : 0 < R) (D : ECanonicalDecomp f g R)
    (hne : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0) : ‖f 0‖ ≤ ‖g 0‖ := by
  have hzero : (0 : ℂ) ∈ closedBall (0 : ℂ) R := by simpa using hR.le
  have he := ecanonical_log_norm_eq f g hf R hR D hne 0 hzero hf0
  have han : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) := fun z _ => hf.analyticAt z
  have hdiv := han.divisor_nonneg
  have hsum : 0 ≤ ∑ᶠ a : ℂ, (divisor f (ball (0 : ℂ) R) a : ℝ) *
      Real.log ‖canonicalFactor R a 0‖ := by
    apply finsum_nonneg
    intro a
    by_cases ha : divisor f (ball (0 : ℂ) R) a = 0
    · simp [ha]
    · have hab : a ∈ ball (0 : ℂ) R :=
        (divisor f (ball (0 : ℂ) R)).supportWithinDomain ha
      have hda : (0 : ℝ) ≤ (divisor f (ball (0 : ℂ) R) a : ℝ) := by
        exact_mod_cast (Function.locallyFinsuppWithin.le_def.mp hdiv a)
      apply mul_nonneg hda
      by_cases ha0 : a = 0
      · simp [ha0]
      · rw [norm_canonicalFactor_zero R hR a]
        apply Real.log_nonneg
        apply (one_le_div (norm_pos_iff.mpr ha0)).2
        exact (mem_ball_zero_iff.mp hab).le
  apply (Real.log_le_log_iff (norm_pos_iff.mpr hf0)
    (norm_pos_iff.mpr (D.ne_zero 0 hzero))).mp
  linarith

/-- A finite canonical decomposition with a zero-free analytic factor that
inherits the disk's boundary bound and has no smaller central norm. -/
theorem exists_ecanonicalDecomp_norm_bounds (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) (R M : ℝ) (hR : 0 < R)
    (hne : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M) :
    ∃ g : ℂ → ℂ, ECanonicalDecomp f g R ∧
      (∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ M) ∧ ‖f 0‖ ≤ ‖g 0‖ := by
  have hmer : Meromorphic f := fun z => (hf.analyticAt z).meromorphicAt
  have hfinite : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := by
    apply hmer.exists_meromorphicOrderAt_ne_top_iff_forall.mp
    refine ⟨0, ?_⟩
    rw [(hf.analyticAt 0).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hf0]
    simp
  obtain ⟨g, D⟩ := (show MeromorphicOn f (closedBall (0 : ℂ) R) from
    fun z _ => hmer z).exists_ecanonicalDecomp (fun z => hfinite z)
  refine ⟨g, D, ?_, ecanonicalDecomp_norm_center_le f g hf hf0 R hR D hne⟩
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (D.analyticOnNhd.differentiableOn.diffContOnCl_ball (Subset.refl _))
  · intro w hw
    rw [frontier_ball (0 : ℂ) hR.ne'] at hw
    rw [ecanonicalDecomp_norm_sphere f g hf R hR D hne w hw]
    exact hbound w hw
  · rwa [closure_ball (0 : ℂ) hR.ne']

end WP.Analysis
