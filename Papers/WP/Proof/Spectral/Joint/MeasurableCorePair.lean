import Papers.WP.Proof.Spectral.V5ActualLaplacian
import Papers.WP.Proof.Spectral.Joint.MeasurableCorePeriod
import Papers.WP.Proof.Spectral.CriticalMatching.LocalTrialTransport.PartialLaplacian

/-! Compact smooth plane pairs descend to actual quotient Laplacian pairs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Metric Function MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal ContDiff

namespace WP.V5.Task2.CriticalMoving.Joint.TestPlane

open WP.Geometry.HyperbolicModel WP.V5.Stage1.MarkedQuotientTransport ActualOperator

/-- Pairs on the plane, with the compact-open topology on both coordinates. -/
def Pair (N : ℕ) : Set (C(ℂ, ℂ) × C(ℂ, ℂ)) :=
  {p | Bounded N p.1 ∧ Bounded N p.2 ∧ ContDiff ℝ (⊤ : ℕ∞) p.1 ∧
    ∀ z : ℍ, -((z.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian ⇑p.1 (z : ℂ) = p.2 (z : ℂ)}

variable {N : ℕ}

instance (N : ℕ) : Nonempty (Pair N) := by
  have h : Bounded N (0 : C(ℂ, ℂ)) := fun _ he => (he rfl).elim
  refine ⟨⟨(0, 0), h, h, contDiff_const, ?_⟩⟩
  intro z
  change _ * Laplacian.laplacian (fun _ : ℂ => (0 : ℂ)) (z : ℂ) = 0
  rw [laplacian_const, Pi.zero_apply, mul_zero]

theorem pair_of_plane {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h : tsupport f ⊆ (fun z : ℍ => (z : ℂ)) '' closedBall UpperHalfPlane.I (N : ℝ)) :
    ∃ p : Pair N, ⇑p.val.1 = f := by
  let g (w : ℂ) := -((w.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian f w
  have hg : Continuous g := by
    have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => f p.2) univ :=
      (hf.comp contDiff_snd).contDiffOn
    exact (WP.V5.Stage1.LocalTrialTransport.hyperbolic_expression_continuous
      isOpen_univ hF).comp_continuous
        (continuous_const (y := (0 : ℝ)) |>.prodMk continuous_id) (fun _ => mem_univ _)
  have hs (z : ℍ) (hz : (z : ℂ) ∈ tsupport f) : dist UpperHalfPlane.I z ≤ N := by
    obtain ⟨y, hy, he⟩ := h hz
    obtain rfl := UpperHalfPlane.coe_injective he
    exact (dist_comm _ _).trans_le (mem_closedBall.mp hy)
  have hBg : Bounded N g := by
    intro z hz
    apply hs z
    by_contra hn
    have he : f =ᶠ[𝓝 (z : ℂ)] (fun _ => 0) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with w hw
      exact notMem_support.mp (fun h' => hw (subset_closure h'))
    apply hz
    unfold g
    rw [(laplacian_congr_nhds he).eq_of_nhds, laplacian_const, Pi.zero_apply, mul_zero]
  exact ⟨⟨(⟨f, hf.continuous⟩, ⟨g, hg⟩), fun z hz => hs z (subset_closure hz),
    hBg, hf, fun _ => rfl⟩, rfl⟩

private theorem lap_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) z) :
    Laplacian.laplacian (∑ i ∈ s, f i) z = ∑ i ∈ s, Laplacian.laplacian (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact congrFun (laplacian_const (E := ℂ) (c := (0 : ℂ))) z
  | @insert a s ha ih =>
    have hs : ContDiffAt ℝ 2 (∑ i ∈ s, f i) z := by
      rw [show (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x by ext; simp]
      exact ContDiffAt.sum (fun i _ => hf i)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, (hf a).laplacian_add hs, ih]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]

theorem period_expression (p : Pair N) (z : ℍ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ (period Γ p.val.1)) (z : ℂ) ∧
    ActualPDE.positiveHyperbolicExpression Γ (period Γ p.val.1) z =
      period Γ p.val.2 (OrbitSurface.projection Γ z) := by
  classical
  obtain ⟨s, hs⟩ := local_finite Γ p.property.1 z
  obtain ⟨t, ht⟩ := local_finite Γ p.property.2.1 z
  let u := s ∪ t
  have h₁ := lift_window Γ p.val.1 u z (by
    filter_upwards [hs] with w hw
    exact fun γ hγ => hw γ (fun hγ' => hγ (Finset.mem_union_left _ hγ')))
  have h₂ := lift_window Γ p.val.2 u z (by
    filter_upwards [ht] with w hw
    exact fun γ hγ => hw γ (fun hγ' => hγ (Finset.mem_union_right _ hγ')))
  let F (γ : Γ) := ⇑p.val.1 ∘ mobiusExpression (γ : SL(2, ℝ))
  have hF (γ : Γ) : ContDiffAt ℝ (⊤ : ℕ∞) (F γ) (z : ℂ) :=
    p.property.2.2.1.contDiffAt.comp (z : ℂ)
      ((mobiusExpression_analytic (γ : SL(2, ℝ)) z).contDiffAt.restrict_scalars ℝ)
  constructor
  · have hh : ContDiffAt ℝ (⊤ : ℕ∞) (∑ γ ∈ u, F γ) (z : ℂ) := by
      rw [show (∑ γ ∈ u, F γ) = fun x => ∑ γ ∈ u, F γ x by ext; simp]
      exact ContDiffAt.sum (fun γ _ => hF γ)
    exact hh.congr_of_eventuallyEq h₁
  unfold ActualPDE.positiveHyperbolicExpression
  rw [(laplacian_congr_nhds h₁).eq_of_nhds, lap_sum u F (z : ℂ)
      (fun γ => (hF γ).of_le (by simp)), Finset.mul_sum,
      ← zeroExtendedLift_coe Γ (period Γ p.val.2) z, h₂.eq_of_nhds, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro γ _
  rw [Function.comp_apply, mobiusExpression_coe]
  exact (positive_hyperbolic_pullback p.val.1 (γ : SL(2, ℝ)) z
    (p.property.2.2.1.contDiffAt.of_le (by simp))).trans (p.property.2.2.2 _)

variable [IsCancelSMul Γ ℍ]

def descend (p : Pair N) : ActualOperator.H Γ × ActualOperator.H Γ :=
  ((memLp_period Γ p.val.1.continuous p.property.1).toLp _,
   (memLp_period Γ p.val.2.continuous p.property.2.1).toLp _)

theorem descend_mem (p : Pair N) : descend Γ p ∈ compactCorePairs Γ := by
  refine ⟨period Γ p.val.1, period Γ p.val.2,
    ⟨?_, memLp_period Γ p.val.1.continuous p.property.1⟩,
    memLp_period Γ p.val.2.continuous p.property.2.1, compact_period Γ p.property.1,
    fun z => (period_expression Γ p z).2, rfl, rfl⟩
  intro w hw
  exact (period_expression Γ p ⟨w, hw⟩).1.contDiffWithinAt

end WP.V5.Task2.CriticalMoving.Joint.TestPlane
