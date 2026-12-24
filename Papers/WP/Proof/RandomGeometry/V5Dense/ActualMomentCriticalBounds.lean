import Papers.WP.Proof.RandomGeometry.V5Dense.ActualMomentRadiusComparison
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseMomentAsymptotic

noncomputable section
set_option autoImplicit false
namespace WP.V5.DensePositiveMoments
open Set Filter WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseM2 WP.V5.DenseShifts
open scoped Topology

/-- The same half-critical radius approaches xc from inside the disk. -/
theorem half_radius_tendsto_left :
    Tendsto (fun x : ℝ => (x+xCritical)/2) (𝓝[<] xCritical) (𝓝[<] xCritical) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : ContinuousAt (fun x : ℝ => (x+xCritical)/2) xCritical := by fun_prop
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1 <;> ring_nf
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change (x+xCritical)/2 < xCritical
    change x < xCritical at hx
    linarith

/-- Actual M2 at the comparison radius is O(epsilon(x)^(-1/2)), with an
explicit positive constant from the proved original critical leading term. -/
theorem half_radius_momentTwo_bound (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[<] xCritical,
      areaMoment P 2 ((x+xCritical)/2) ≤ C/Real.sqrt (1-x/xCritical) := by
  let C0 := Real.sqrt (2/(criticalB*xCritical))
  have hC0 : 0 < C0 := Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos criticalB_pos critical_x_pos))
  have ht := (momentTwo_critical_leading P).comp half_radius_tendsto_left
  have hevent := ht.eventually_lt_const (show C0 < 2*C0 by linarith)
  refine ⟨2*C0*Real.sqrt 2,by positivity,?_⟩
  filter_upwards [hevent,self_mem_nhdsWithin] with x hx hxc
  have hε : 0 < 1-x/xCritical := sub_pos.mpr ((div_lt_one critical_x_pos).mpr hxc)
  have hdef : 1-((x+xCritical)/2)/xCritical=(1-x/xCritical)/2 := by field_simp [critical_x_pos.ne'];ring
  have hs2 : 0 < Real.sqrt (2 : ℝ) := by positivity
  simp only [Function.comp_apply] at hx
  rw [hdef,Real.sqrt_div hε.le] at hx
  have hr : (Real.sqrt (1-x/xCritical)*areaMoment P 2 ((x+xCritical)/2))/Real.sqrt 2 ≤ 2*C0 := by
    simpa only [div_mul_eq_mul_div] using hx.le
  have hm := (div_le_iff₀ hs2).mp hr
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hε)).mpr
  nlinarith only [hm]

/-- All original area moments are nonnegative at physical radii. -/
theorem actual_moment_nonnegative (P : PsiTheory) (a x : ℝ) (hx : 0 ≤ x) :
    0 ≤ areaMoment P a x := by
  unfold areaMoment
  exact tsum_nonneg (fun j => mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (general_planar_type_weight_nonneg P _ _ hx))

/-- The source optimal moment exponent for EVERY fixed real a>=2, with
constants before x. This is proved from the same actual positive series and
its original M2 Puiseux; no derivative estimate or moment is an input field. -/
theorem actual_moment_critical_bound (P : PsiTheory) (a : ℝ) (ha : 2 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[<] xCritical,
      areaMoment P a x ≤ C*(1-x/xCritical)^(-(a-3/2 : ℝ)) := by
  let N := Nat.ceil (a-2)+2
  have hN : 2 ≤ N := by dsimp [N];omega
  have haN : a-2 ≤ (N : ℝ) := by
    have hc : a-2 ≤ (Nat.ceil (a-2) : ℝ) := Nat.le_ceil _
    dsimp only [N]
    push_cast
    linarith
  obtain ⟨C0,hC0,hM2⟩ := half_radius_momentTwo_bound P
  let C := (2*(N : ℝ))^(a-2)*C0
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < 2*N by omega)) _) hC0
  refine ⟨C,hC,?_⟩
  filter_upwards [hM2,self_mem_nhdsWithin,
      (eventually_gt_nhds critical_x_pos).filter_mono nhdsWithin_le_nhds] with x hx hxc hxp
  have hε : 0 < 1-x/xCritical := sub_pos.mpr ((div_lt_one critical_x_pos).mpr hxc)
  have hrad := actual_moment_deficit_comparison P a ha N hN haN x ⟨hxp.le,hxc⟩
  have hcoeff : 0 ≤ (2*(N : ℝ)/(1-x/xCritical))^(a-2) := Real.rpow_nonneg (by positivity) _
  apply hrad.trans
  apply (mul_le_mul_of_nonneg_left hx hcoeff).trans_eq
  dsimp only [C]
  rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ 2*(N : ℝ)) hε.le,Real.sqrt_eq_rpow,
    show -(a-3/2 : ℝ)=-((a-2)+(1/2 : ℝ)) by ring,Real.rpow_neg hε.le,Real.rpow_add hε]
  field_simp [(Real.rpow_pos_of_pos hε (a-2)).ne',(Real.rpow_pos_of_pos hε (1/2)).ne']

/-- Original critical-radius Big-O, prior to choosing a genus/cusp family. -/
theorem actual_moment_critical_bigO (P : PsiTheory) (a : ℝ) (ha : 2 ≤ a) :
    (areaMoment P a) =O[𝓝[<] xCritical] (fun x : ℝ => (1-x/xCritical)^(-(a-3/2 : ℝ))) := by
  obtain ⟨C,hC,hbound⟩ := actual_moment_critical_bound P a ha
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [hbound,self_mem_nhdsWithin,
      (eventually_gt_nhds critical_x_pos).filter_mono nhdsWithin_le_nhds] with x hx hxc hxp
  have hε : 0 < 1-x/xCritical := sub_pos.mpr ((div_lt_one critical_x_pos).mpr hxc)
  rw [Real.norm_eq_abs,abs_of_nonneg (actual_moment_nonnegative P a x hxp.le),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hε.le _)]
  exact hx

/-- The whole all-real-a moment clause in dense-scales, for the actual
integer saddle under the paper's unrestricted dense growth hypothesis. -/
theorem dense_all_real_moment_bound (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∀ a : ℝ, 2 ≤ a →
      (fun g => areaMoment P a (primitiveSaddleX g (n g))) =O[atTop]
        (fun g => Real.rpow (denseEpsilon g (n g)) (-(a-3/2))) := by
  intro a ha
  simpa only [Function.comp_def,denseEpsilon,Real.rpow_eq_pow] using
    (actual_moment_critical_bigO P a ha).comp_tendsto (dense_saddle_tendsto_left n hn)

#print axioms half_radius_tendsto_left
#print axioms half_radius_momentTwo_bound
#print axioms actual_moment_nonnegative
#print axioms actual_moment_critical_bound
#print axioms actual_moment_critical_bigO
#print axioms dense_all_real_moment_bound
end WP.V5.DensePositiveMoments
