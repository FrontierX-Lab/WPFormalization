import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFiniteProxyLower
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFiniteProxyOrdinaryBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyNearestTimesLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourCosts

/-! The two inequalities of (70) in any common actual contour-label
and ordinary finite leaf-proxy limit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set Filter Asymptotics Real
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling WP.V5.Brownian.TangentCoding

private theorem actualOrdinaryContourLabelValue_at_leaf (t : StrictFiniteTree 0)
    (i : Fin (t.val.1.numLeaves+1)) :
    actualOrdinaryContourLabelValue t (actualFiniteContourLeafTimes t.val.1.numLeaves t i) =
      actualFiniteContourLeafLabel t i :=
  actualOppositeContourLabelValue_at_leaf t i

/-- The true nearest finite leaf reads the limiting label at its
original time under the uniform ordinary label convergence. -/
theorem original_scaled_nearest_leaf_label_tendsto
    (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (hGood : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree n).val.1.numLeaves (tree n))
    (Z : C(ℝ,ℝ))
    (hLabels : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε)
    (v : I) :
    let N (n : ℕ) := (tree n).val.1.numLeaves
    let T (n : ℕ) := actualFiniteContourLeafTimes (N n) (tree n)
    Tendsto (fun n => ((N n:ℝ)+1)^(-(1/4:ℝ)) *
      actualFiniteContourLeafLabel (tree n) (nearestLeafIndex (T n) v)) atTop (𝓝 (Z v)) := by
  intro N T
  let x (n : ℕ) := (N n:ℝ)+1
  let a (n : ℕ) := (x n)^(-(1/4:ℝ))
  have hU (v : I) := original_nearest_leaf_time_tendsto_of_path_good tree hSize hGood v
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/2 := half_pos hε
  have hV := (Z.continuous.comp continuous_subtype_val).continuousAt.tendsto.comp (hU v)
  filter_upwards [hLabels (ε/2) hε',hV.eventually (Metric.ball_mem_nhds (Z v) hε')] with n hn hDist
  let j := nearestLeafIndex (T n) v
  have hL := hn (T n j)
  rw [actualOrdinaryContourLabelValue_at_leaf] at hL
  have hClose : |Z (T n j)-Z v| < ε/2 := by
    exact Real.dist_eq (Z (T n j)) (Z v) ▸ hDist
  rw [Real.dist_eq]
  refine (abs_sub_le _ (Z (T n j)) _).trans_lt ?_
  change |a n*actualFiniteContourLeafLabel (tree n) j-Z (T n j)| < ε/2 at hL
  linarith only [hL,hClose]

/-- The original finite geometry gives both inequalities of (70)
on the same contour-label and proxy limit. The label path here already
contains its original deterministic scaling constant. -/
theorem original_proxy_eq70_bounds_of_joint_limit
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (hGood : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree n).val.1.numLeaves (tree n))
    (Z : C(ℝ,ℝ)) (D : C(I×I,ℝ))
    (hLabels : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε)
    (hProxy : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (tree n).val.1.numLeaves (tree n) s t-D (s,t)| < ε)
    (s t : I) :
    |Z s-Z t|/2 ≤ D (s,t) ∧ D (s,t) ≤ circleLabelCost 1 Z s t/2 := by
  let N (n : ℕ) := (tree n).val.1.numLeaves
  let x (n : ℕ) := (N n:ℝ)+1
  let a (n : ℕ) := (x n)^(-(1/4:ℝ))
  let T (n : ℕ) := actualFiniteContourLeafTimes (N n) (tree n)
  let u (n : ℕ) (v : I) := nearestLeafTime (T n) v
  let p (n : ℕ) := a n*actualFiniteContourProxyDistance F (N n) (tree n) s t
  have hP : Tendsto p atTop (𝓝 (D (s,t))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hProxy ε hε] with n hn
    simpa only [Real.dist_eq,p,a,x,N] using hn s t
  have hX : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hSize)
  have hA : Tendsto a atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp hX
  have hPos (n : ℕ) : 0 ≤ a n := by dsimp only [a,x,N]; positivity
  have hU (v : I) : Tendsto (fun n => u n v) atTop (𝓝 v) :=
    original_nearest_leaf_time_tendsto_of_path_good tree hSize hGood v
  have hVal (v : I) : Tendsto
    (fun n => a n*actualFiniteContourLeafLabel (tree n) (nearestLeafIndex (T n) v)) atTop (𝓝 (Z v)) :=
    original_scaled_nearest_leaf_label_tendsto tree hSize hGood Z hLabels v
  constructor
  · have hL : Tendsto (fun n => |a n*actualFiniteContourLeafLabel (tree n) (nearestLeafIndex (T n) s)-
          a n*actualFiniteContourLeafLabel (tree n) (nearestLeafIndex (T n) t)|/2) atTop
        (𝓝 (|Z s-Z t|/2)) := ((hVal s).sub (hVal t)).abs.div_const _
    have hE : Tendsto (fun n => p n+6*a n) atTop (𝓝 (D (s,t))) := by
      simpa only [mul_zero,add_zero] using hP.add (hA.const_mul (6:ℝ))
    apply le_of_tendsto_of_tendsto hL hE
    filter_upwards [hGood] with n hn
    have hBound := actual_finite_proxy_nearest_leaf_label_lower F (tree n) hn.1 s t
    have h := mul_le_mul_of_nonneg_left hBound (hPos n)
    change _ ≤ p n+6*a n
    rw [←mul_sub,abs_mul,abs_of_nonneg (hPos n)]
    linarith only [h]
  · have hCost : Tendsto (fun n => circleLabelCost 1 Z (u n s) (u n t)/2) atTop
      (𝓝 (circleLabelCost 1 Z s t/2)) := by
      have hC := continuous_circleLabelCost 1
      have hConst : Tendsto (fun _ : ℕ => Z) atTop (𝓝 Z) := tendsto_const_nhds
      have hPair := hConst.prodMk_nhds ((hU s).prodMk_nhds (hU t))
      exact (hC.continuousAt.tendsto.comp hPair).div_const _
    have hLog : Tendsto (fun n => a n*Real.log (x n)) atTop (𝓝 0) := by
      apply ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp hX).congr
      intro n
      have hx : 0 < x n := by dsimp only [x,N]; positivity
      change Real.log (x n)/(x n)^(1/4:ℝ) = a n*Real.log (x n)
      change Real.log (x n)/(x n)^(1/4:ℝ) = (x n)^(-(1/4:ℝ))*Real.log (x n)
      rw [Real.rpow_neg hx.le,div_eq_mul_inv,mul_comm]
    have hErr : Tendsto (fun n => a n*(2*Real.log (x n)+10)) atTop (𝓝 0) := by
      have hh := (hLog.const_mul (2:ℝ)).add (hA.mul_const (10:ℝ))
      simpa only [mul_zero,zero_mul,add_zero,mul_add,←mul_assoc,mul_comm (2:ℝ)]
        using hh
    by_contra! h
    let ε := (D (s,t)-circleLabelCost 1 Z s t/2)/4
    have hε : 0 < ε := by dsimp only [ε]; linarith only [h]
    have hUpperLim : Tendsto (fun n => circleLabelCost 1 Z (u n s) (u n t)/2+2*ε+
        a n*(2*Real.log (x n)+10)) atTop (𝓝 (circleLabelCost 1 Z s t/2+2*ε)) := by
      simpa only [add_zero] using (hCost.add_const (2*ε)).add hErr
    have hBound : D (s,t) ≤ circleLabelCost 1 Z s t/2+2*ε := by
      apply le_of_tendsto_of_tendsto hP hUpperLim
      filter_upwards [hLabels ε hε,hGood] with n hl hG
      have hUp := actual_finite_ordinary_proxy_upper_at_nearest_leaves F (tree n) hG.1 Z Z.continuous ε
        hε.le s t (fun v => (hl v).le)
      have hn : 0 < (N n:ℝ) := Nat.cast_pos.mpr ((show 0 < 2 by decide).trans_le hG.1)
      have hLn : Real.log (N n:ℝ) ≤ Real.log (x n) :=
        Real.log_le_log hn (le_add_of_nonneg_right zero_le_one)
      have hErrN : a n*(2*Real.log (N n:ℝ)+10) ≤ a n*(2*Real.log (x n)+10) :=
        mul_le_mul_of_nonneg_left (by linarith only [hLn]) (hPos n)
      exact hUp.trans (add_le_add le_rfl hErrN)
    dsimp only [ε] at hBound
    linarith only [h,hBound]

end WP.V5.Brownian.BC
