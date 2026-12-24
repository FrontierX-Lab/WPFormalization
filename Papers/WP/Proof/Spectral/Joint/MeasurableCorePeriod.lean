import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCompactGreen
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.MobiusLaplacian

/-! Complex periodization of a bounded-support test over the literal deck action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Metric Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal ContDiff

namespace WP.V5.Task2.CriticalMoving.Joint.TestPlane

open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Stage1.MarkedQuotientTransport ActualOperator

/-- A uniform support bound on the upper half-plane. -/
def Bounded (N : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℍ, f (z : ℂ) ≠ 0 → dist UpperHalfPlane.I z ≤ N

variable (Γ : Subgroup SL(2, ℝ)) {N : ℕ} {f : ℂ → ℂ}

/-- The deck orbit sum evaluated at any chosen representative. -/
def period (f : ℂ → ℂ) (q : ActualPDE.Surface Γ) : ℂ :=
  ∑' γ : Γ, f ((γ • (OrbitSurface.projection_surjective Γ q).choose : ℍ) : ℂ)

theorem period_projection (f : ℂ → ℂ) (z : ℍ) :
    period Γ f (OrbitSurface.projection Γ z) = ∑' γ : Γ, f ((γ • z : ℍ) : ℂ) := by
  let w := (OrbitSurface.projection_surjective Γ (OrbitSurface.projection Γ z)).choose
  have h : OrbitSurface.projection Γ z = OrbitSurface.projection Γ w :=
    (OrbitSurface.projection_surjective Γ (OrbitSurface.projection Γ z)).choose_spec.symm
  obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp h
  change (∑' γ : Γ, f ((γ • w : ℍ) : ℂ)) = _
  rw [← hδ]
  simp_rw [← mul_smul]
  exact (Equiv.mulRight δ).tsum_eq (fun γ : Γ => f ((γ • z : ℍ) : ℂ))

variable [DiscreteTopology Γ]

theorem local_finite (h : Bounded N f) (z : ℍ) :
    ∃ s : Finset Γ, ∀ᶠ w in 𝓝 (z : ℂ), ∀ γ ∉ s, f (mobiusExpression (γ : SL(2, ℝ)) w) = 0 := by
  obtain ⟨s, hs⟩ := orbitPeriodized_eventually_finite Γ f h z
  refine ⟨s, ?_⟩
  filter_upwards [hs, UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw hw'
  intro γ hγ
  let v : ℍ := ⟨w, hw'⟩
  have hEq : mobiusComplex (γ : SL(2, ℝ)) w = mobiusExpression (γ : SL(2, ℝ)) w := by
    change mobiusComplex (γ : SL(2, ℝ)) (v : ℂ) = mobiusExpression (γ : SL(2, ℝ)) (v : ℂ)
    rw [mobiusExpression_coe, mobiusComplex, UpperHalfPlane.ofComplex_apply]
  rw [← hEq]
  exact hw γ hγ

omit [DiscreteTopology Γ] in
theorem lift_window (f : ℂ → ℂ) (s : Finset Γ) (z : ℍ)
    (h : ∀ᶠ w in 𝓝 (z : ℂ), ∀ γ ∉ s, f (mobiusExpression (γ : SL(2, ℝ)) w) = 0) :
    ActualPDE.zeroExtendedLift Γ (period Γ f) =ᶠ[𝓝 (z : ℂ)]
      (∑ γ ∈ s, f ∘ mobiusExpression (γ : SL(2, ℝ))) := by
  filter_upwards [h, UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw hw'
  let v : ℍ := ⟨w, hw'⟩
  change ActualPDE.zeroExtendedLift Γ (period Γ f) (v : ℂ) = _
  rw [zeroExtendedLift_coe, period_projection, Finset.sum_apply]
  change _ = ∑ γ ∈ s, f (mobiusExpression (γ : SL(2, ℝ)) (v : ℂ))
  simp_rw [mobiusExpression_coe]
  apply tsum_eq_sum
  intro γ hγ
  simpa only [mobiusExpression_coe] using! (show f (mobiusExpression (γ : SL(2, ℝ)) (v : ℂ)) = 0
    from hw γ hγ)

theorem continuous_period (hf : Continuous f) (h : Bounded N f) : Continuous (period Γ f) := by
  apply (OrbitSurface.continuous_iff Γ _).mpr
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨s, hs⟩ := local_finite Γ h z
  have hh : ContinuousAt (ActualPDE.zeroExtendedLift Γ (period Γ f)) (z : ℂ) := by
    apply ContinuousAt.congr _ (lift_window Γ f s z hs).symm
    classical
    clear hs
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact continuousAt_const
    | @insert γ t hγ ih =>
      rw [Finset.sum_insert hγ]
      exact (hf.continuousAt.comp (mobiusExpression_analytic (γ : SL(2, ℝ)) z).continuousAt).add ih
  have hcomp := hh.comp UpperHalfPlane.continuous_coe.continuousAt
  simpa only [Function.comp_def, zeroExtendedLift_coe] using hcomp

variable [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem support_period (h : Bounded N f) :
    support (period Γ f) ⊆ OrbitSurface.projection Γ '' closedBall UpperHalfPlane.I N := by
  intro q hq
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  by_contra hn
  apply hq
  rw [period_projection]
  have hzero (γ : Γ) : f ((γ • z : ℍ) : ℂ) = 0 := by
    by_contra ht
    exact hn ⟨γ • z, mem_closedBall.mpr ((dist_comm _ _).trans_le (h _ ht)),
      OrbitSurface.projection_smul Γ γ z⟩
  simp only [hzero, tsum_zero]

omit [IsCancelSMul Γ ℍ] in
theorem compact_period (h : Bounded N f) : HasCompactSupport (period Γ f) := by
  have hK := (isCompact_closedBall UpperHalfPlane.I (N : ℝ)).image
    (OrbitSurface.continuous_projection Γ)
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal (support_period Γ h) hK.isClosed)

theorem memLp_period (hf : Continuous f) (h : Bounded N f) :
    MemLp (period Γ f) 2 (ActualPDE.surfaceArea Γ) :=
  (continuous_period Γ hf h).memLp_of_hasCompactSupport (compact_period Γ h)

end WP.V5.Task2.CriticalMoving.Joint.TestPlane
