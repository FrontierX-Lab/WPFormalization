import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourPushLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceMovingClip
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceSum

/-! On compact support, a moving cutoff only removes the centred inner disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set MeasureTheory
open scoped ContDiff Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville.Puncture
namespace Slice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {f w : E × ℂ → ℝ} {σ : E → ℂ} {r : ℝ}
local notation "tail" n:max => (1 - (fun p : E × ℂ => annulus ((n : ℝ) + 1) (Prod.snd p)))
local notation "D₀" => closedBall (0 : ℂ) r
local notation "Fg" => f ∘ shift σ

omit [NormedSpace ℝ E] in
theorem masked_support (hk : HasCompactSupport f) (hσ : ContinuousAt σ a)
    (h₀ : σ a = 0) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ y in 𝓝 a, ∀ z ∉ D₀,
      ((tail n) * (Fg)) (y, z) = 0 := by
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn (continuous_snd.continuousOn
    (s := tsupport f))
  have h : ∀ᶠ y in 𝓝 a, ‖σ y‖ < 1 :=
    hσ.norm.eventually (gt_mem_nhds (show ‖σ a‖ < 1 by rw [h₀, norm_zero]; exact zero_lt_one))
  have hc := (isCompact_closedBall (0 : ℂ) (M + 1)).diff
    (isOpen_ball (x := (0 : ℂ)) (ε := r))
  filter_upwards [annulus_away hc (fun h => h.2 (mem_ball_self hr))] with n hn
  filter_upwards [h] with y hy z hz
  by_cases hf : f (y, σ y + z) = 0
  · exact mul_eq_zero_of_right _ hf
  have hd : ‖σ y + z‖ ≤ M := hM _ (subset_tsupport _ hf)
  have hp : z ∈ closedBall (0 : ℂ) (M + 1) := by
    rw [mem_closedBall_zero_iff]
    simpa only [add_sub_cancel_left] using (norm_sub_le (σ y + z) (σ y)).trans
      (add_le_add hd hy.le)
  have he := (hn z ⟨hp, fun h => hz (ball_subset_closedBall h)⟩).self_of_nhds
  exact mul_eq_zero_of_left (sub_eq_zero.mpr he.symm) _

theorem masked_difference (hk : HasCompactSupport f) (hσ : ContinuousAt σ a)
    (h₀ : σ a = 0) (hr : 0 < r) (hi : SmoothIntegral a f)
    (ht : ∀ n : ℕ, ∀ y ∈ ball a r, IntegrableOn
      (fun z => ((tail n) * (Fg)) (y, z)) D₀) :
    ∀ᶠ n : ℕ in atTop,
      push (mask σ n * f) =ᶠ[𝓝 a] push f - diskPush r (tail n * (Fg)) := by
  filter_upwards [masked_support hk hσ h₀ hr] with n hn
  filter_upwards [hi.1, hn, ball_mem_nhds a hr] with y hy hs hr'
  have hj : Integrable (fun z => (Fg) (y, z)) :=
    ((measurePreserving_add_left (volume : Measure ℂ) (σ y)).integrable_comp_emb
      (Homeomorph.addLeft (σ y)).measurableEmbedding (g := fun z => f (y, z))).mpr hy
  have he : Integrable (fun z => (tail n * (Fg)) (y, z)) :=
    (ht n y hr').integrable_of_forall_notMem_eq_zero hs
  unfold push diskPush
  rw [Pi.sub_apply, setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ← integral_add_left_eq_self (fun z => (mask σ n * f) (y, z)) (σ y),
    ← integral_add_left_eq_self (fun z => f (y, z)) (σ y)]
  refine Eq.trans ?_ (integral_sub hj he)
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, mask, Function.comp_apply,
    shift, add_sub_cancel_left]
  ring

theorem masked_hessian_limit (J : E → E)
    (hk : HasCompactSupport f) (hσ : ContinuousAt σ a)
    (h₀ : σ a = 0) (hr : 0 < r) (hi : SmoothIntegral a f)
    (ht : ∀ n : ℕ, (∀ y ∈ ball a r, IntegrableOn
      (fun z => ((tail n) * (Fg)) (y, z)) D₀) ∧
      ContDiffOn ℝ ∞ (diskPush r (tail n * (Fg))) (ball a r))
    (b c : E)
    (h : Tendsto (fun n : ℕ => hessian J (diskPush r (tail n * (Fg))) b c a)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => hessian J (push (mask σ n * f)) b c a) atTop
      (𝓝 (hessian J (push f) b c a)) := by
  have H := (tendsto_const_nhds (x := hessian J (push f) b c a)).sub h
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [masked_difference hk hσ h₀ hr hi (fun n => (ht n).1)] with n hn
  have hv := (ht n).2.contDiffAt (ball_mem_nhds a hr)
  rw [leaf_hessian_germ hn]
  symm
  apply eq_sub_iff_add_eq.mpr
  rw [← hessian_add (u := push f - diskPush r (tail n * (Fg))) J (hi.2.sub hv) hv, sub_add_cancel]

end Slice
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
