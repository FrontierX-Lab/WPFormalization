import Papers.WP.Proof.Spectral.Joint.MeasurableCorePair

/-! Uniform continuity of the periodization on each compact support window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Metric Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Task2.CriticalMoving.Joint.TestPlane

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]

local notation "o" => UpperHalfPlane.I

private def deck (N : ℕ) :=
  (finite_bounded_deck_displacement Γ o (2 * N)).toFinset

variable {N : ℕ}

private theorem finite_sum {f : ℂ → ℂ} (h : Bounded N f) (z : ℍ)
    (hz : z ∈ closedBall o N) :
    period Γ f (OrbitSurface.projection Γ z) =
      ∑ γ ∈ deck Γ N, f ((γ • z : ℍ) : ℂ) := by
  rw [period_projection]
  apply tsum_eq_sum
  intro γ hγ
  by_contra hn
  apply hγ
  apply (finite_bounded_deck_displacement Γ o (2 * N)).mem_toFinset.mpr
  change dist o (γ • o) ≤ 2 * (N : ℝ)
  have hDist : dist (γ • z) (γ • o) = dist z o := (isometry_smul ℍ (γ : SL(2, ℝ))).dist_eq _ _
  exact (dist_triangle o (γ • z) (γ • o)).trans (by
    rw [hDist]; linarith [mem_closedBall.mp hz, h _ hn])

private theorem norm_bound {f g : ℂ → ℂ} (hf : Bounded N f) (hg : Bounded N g)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z ∈ (fun w : ℍ => (w : ℂ)) '' closedBall o (N : ℝ), dist (f z) (g z) < δ)
    (q : ActualPDE.Surface Γ) :
    ‖period Γ f q - period Γ g q‖ ≤ ((deck Γ N).card : ℝ) * δ := by
  by_cases hq : q ∈ OrbitSurface.projection Γ '' closedBall o N
  · obtain ⟨z, hz, rfl⟩ := hq
    rw [finite_sum Γ hf z hz, finite_sum Γ hg z hz, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro γ _
    by_cases hw : γ • z ∈ closedBall o N
    · rw [← dist_eq_norm]
      exact (h _ ⟨_, hw, rfl⟩).le
    have hz' : ¬ dist o (γ • z) ≤ (N : ℝ) := by simpa only [mem_closedBall, dist_comm] using hw
    rw [not_ne_iff.mp (fun hn => hz' (hf _ hn)), not_ne_iff.mp (fun hn => hz' (hg _ hn)),
      sub_self, norm_zero]
    exact hδ
  rw [notMem_support.mp (fun hn => hq (support_period Γ hf hn)),
    notMem_support.mp (fun hn => hq (support_period Γ hg hn)), sub_self, norm_zero]
  exact mul_nonneg (Nat.cast_nonneg _) hδ

variable [IsCancelSMul Γ ℍ] [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

private theorem continuous_apply {X : Type*} [TopologicalSpace X]
    (f : X → C(ℂ, ℂ)) (hf : Continuous f) (hb : ∀ x, Bounded N (f x)) :
    Continuous (fun x => (memLp_period Γ (f x).continuous (hb x)).toLp _) := by
  let a : ℝ := ((measureUnivNNReal (ActualPDE.surfaceArea Γ) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹)
  let C := a * (deck Γ N).card
  have hC : 0 ≤ C := by unfold C a; positivity
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (C + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hε' : C * δ < ε := by
    rw [show C * δ = C * ε / (C + 1) by unfold δ; rw [mul_div_assoc], div_lt_iff₀ (by positivity)]
    linarith
  have hK := (isCompact_closedBall o (N : ℝ)).image UpperHalfPlane.continuous_coe
  have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (hf.tendsto x) _ hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with y hy
  rw [dist_comm, dist_eq_norm, ← MemLp.toLp_sub]
  apply lt_of_le_of_lt _ hε'
  unfold C
  rw [mul_assoc]
  apply Lp.norm_le_of_ae_bound (by positivity)
  filter_upwards [((memLp_period Γ (f x).continuous (hb x)).sub
    (memLp_period Γ (f y).continuous (hb y))).coeFn_toLp] with q hq
  rw [hq, Pi.sub_apply]
  exact norm_bound Γ (hb x) (hb y) hδ.le hy q

theorem continuous_descend : Continuous (fun p : Pair N => descend Γ p) :=
  (continuous_apply Γ (fun p : Pair N => p.val.1) continuous_subtype_val.fst
    (fun p => p.property.1)).prodMk
  (continuous_apply Γ (fun p : Pair N => p.val.2) continuous_subtype_val.snd
    (fun p => p.property.2.1))

end WP.V5.Task2.CriticalMoving.Joint.TestPlane
