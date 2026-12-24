import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapBadBudget

/-! P.3 controls the sum of the true one-cap intensity weighted by the
fibre error. The fixed score window uses the actual (M_4) term. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP.RandomGeometry WP.External WP.V5.EndpointWaists WP.V5.Stage1.SinglePlanar
open WP.V5.DenseGeometry WP.V5.DenseScales WP.V5.DenseShifts

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (C : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H C)

include MI in
private theorem subcubic_cap_window_mean_envelope (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0)) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᶠ g in atTop, ∀ j ∈ capScoreMarkIndices g (n g) (Icc 1 2),
      (∫ X : G.Moduli g (n g) (fun _=>0),
        (H.planarCount X (j+2) (capScoreRadius P g (n g) (j+2) t) : ℝ)
        ∂wpProbability G g (n g)) ≤
      4*(t^2*denseCapMarkWeight P (primitiveSaddleX g (n g)) j) := by
  classical
  let Lmax := fun g => t*2/(denseEpsilon g (n g)*denseS P g (n g))
  have hL := subcubic_physical_waist_zero P n hn hsub t 2
  have hExp : Tendsto (fun g => Real.exp (Lmax g)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero,Function.comp_def,Lmax] using Real.continuous_exp.continuousAt.tendsto.comp hL
  filter_upwards [dense_shifts_uniform P n hn 2 1 (by norm_num),
    hExp.eventually_lt_const (by norm_num : (1:ℝ)<2),eventually_ge_atTop (2:ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hShift hExp hg hng
  intro j hj
  simp only [capScoreMarkIndices,Finset.mem_filter] at hj
  obtain ⟨hjr,hjm⟩ := hj
  have hjn : j+2 ≤ n g := by have := Finset.mem_range.mp hjr; omega
  obtain ⟨hx,hε,_,_,hS⟩ := dense_parameters_positive P g (n g) (by omega) hng
  have hm : denseEpsilon g (n g)*((j:ℝ)+1) ≤ 2 := by
    simpa only [capMark,Nat.cast_add,Nat.cast_ofNat,add_sub_assoc,show (2:ℝ)-1=1 by norm_num]
      using hjm.2
  have hwindow : ((j+1:ℕ):ℝ) ≤ 2/denseEpsilon g (n g) := by
    push_cast
    exact (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hm)
  have hd : shiftedRatio P g (n g) (j+1) ≤ 2 := by
    have := (abs_le.mp (hShift _ hwindow)).2
    linarith
  have hshort : capScoreRadius P g (n g) (j+2) t ≤ Lmax g := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwindow ht) hS.le
    push_cast at h
    unfold capScoreRadius
    rw [Nat.cast_add,Nat.cast_ofNat,show (j:ℝ)+2-1=(j:ℝ)+1 by ring]
    exact h.trans_eq (by dsimp [Lmax]; ring)
  have hw : 0 ≤ t^2*denseCapMarkWeight P (primitiveSaddleX g (n g)) j :=
    mul_nonneg (sq_nonneg _) (denseCapMarkWeight_nonneg P ⟨hx.1.le,hx.2⟩ j)
  obtain ⟨_,hUpper⟩ := original_cap_one_mean_between H C MI g (n g) j hg hjn t ht
  apply hUpper.trans
  have hExp' := (Real.exp_le_exp.mpr hshort).trans hExp.le
  calc
    _ ≤ Real.exp (capScoreRadius P g (n g) (j+2) t) *
        (2*(t^2*denseCapMarkWeight P (primitiveSaddleX g (n g)) j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hw) (Real.exp_pos _).le
    _ ≤ 2*(2*(t^2*denseCapMarkWeight P (primitiveSaddleX g (n g)) j)) :=
      mul_le_mul_of_nonneg_right hExp' (by positivity)
    _ = _ := by ring

include MI in
/-- Exact numerical bound for the true weighted cap mean in (P.3).
The first term collects the old cutoff and height errors. The only
quadratic contribution is the original fourth moment defect. -/
theorem subcubic_weighted_bad_cap_intensity_bound (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0)) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᶠ g in atTop, ∀ d : ℝ, 0 ≤ d →
      (∑ j ∈ capScoreMarkIndices g (n g) (Icc 1 2),
        ENNReal.ofReal (d + capScoreRadius P g (n g) (j+2) t ^ 2/16) *
        (∫⁻ X : G.Moduli g (n g) (fun _=>0),
          (H.planarCount X (j+2) (capScoreRadius P g (n g) (j+2) t) : ℝ≥0∞)
          ∂wpProbability G g (n g))) ≤
        ENNReal.ofReal (4*t^2*d + (t^4/4) *
          (denseQ g (n g)*areaMoment P 4 (primitiveSaddleX g (n g))/denseS P g (n g)^4)) := by
  filter_upwards [subcubic_cap_window_mean_envelope H C MI n hn hsub t ht,
    eventually_ge_atTop (2:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hEach hg hng
  intro d hd
  let I := capScoreMarkIndices g (n g) (Icc 1 2)
  let w := fun j => t^2*denseCapMarkWeight P (primitiveSaddleX g (n g)) j
  let L := fun j => capScoreRadius P g (n g) (j+2) t
  let b := fun j => d+(L j)^2/16
  have hpos := dense_parameters_positive P g (n g) (by omega) hng
  have hw (j : ℕ) : 0 ≤ w j := mul_nonneg (sq_nonneg _) (denseCapMarkWeight_nonneg P
    ⟨hpos.1.1.le,hpos.1.2⟩ j)
  have hb (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  have hUn (j : ℕ) :
      (∫⁻ X : G.Moduli g (n g) (fun _=>0), (H.planarCount X (j+2) (L j) : ℝ≥0∞)
        ∂wpProbability G g (n g)) =
      ENNReal.ofReal (∫ X : G.Moduli g (n g) (fun _=>0), (H.planarCount X (j+2) (L j) : ℝ)
        ∂wpProbability G g (n g)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (single_planar_integrable G C MI hg (j+2) (L j))
      (Eventually.of_forall (fun _ => Nat.cast_nonneg _))]
    exact lintegral_congr fun _ => (ENNReal.ofReal_natCast _).symm
  change (∑ j ∈ I, ENNReal.ofReal (b j) *
    (∫⁻ X, (H.planarCount X (j+2) (L j):ℝ≥0∞) ∂wpProbability G g (n g))) ≤ _
  calc
    _ ≤ ∑ j ∈ I, ENNReal.ofReal (b j * (4*w j)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [hUn,ENNReal.ofReal_mul (hb j)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hEach j hj))
    _ = ENNReal.ofReal (∑ j ∈ I, b j * (4*w j)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity [hb j,hw j])]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hMass := (capScoreMarkMass_nonneg_le_one P (g:=g) (n:=n g)
        (by omega) hng (Icc 1 2)).2
      have hW : ∑ j ∈ I,w j ≤ t^2 := by
        simp only [w,←Finset.mul_sum]
        exact mul_le_of_le_one_right (sq_nonneg _) hMass
      have hQ := cap_score_quadratic_opening_budget P (g:=g) (n:=n g) (by omega) hng I t
      have hSplit : (∑ j ∈ I, b j*(4*w j)) =
          (4*d)*(∑ j ∈ I,w j) + (1/4)*(∑ j ∈ I,w j*(L j)^2) := by
        rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by dsimp [b]; ring)
      rw [hSplit]
      have h1 := mul_le_mul_of_nonneg_left hW (show 0 ≤ 4*d by positivity)
      have h2 := mul_le_mul_of_nonneg_left hQ (by norm_num : (0:ℝ)≤1/4)
      convert add_le_add h1 h2 using 1; ring

end WP.V5.DenseCapCount
