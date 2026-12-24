import Papers.WP.Proof.Spectral.Huang.Polynomial.BumpDictionary
import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalSpectralObjects
import Papers.WP.Proof.Spectral.ActualMovingTests.Coordinate
import Mathlib.Analysis.Calculus.BumpFunction.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualPrefix
open Set MeasureTheory CriticalCountProof CriticalMeanProof ActualMovingTests

/-- A genuine C-infinity compact test, not a majorant supplied as a field. -/
lemma interval_smooth_test (q a b:ℝ)(hq:1 < q)(hqa:q < a)(hab:a ≤ b) :
    ∃ ψ:ℝ→ℝ,ExceptionalTest ψ ∧ (∀x,0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀x∈Icc a b,ψ x=1) ∧ (∀x,x ≤ q → ψ x=0) := by
  let c:ℝ:=(a+b)/2
  let e:ℝ:=(a-q)/4
  let f:ContDiffBump c:=
    {rIn:=(b-a)/2+e
     rOut:=(b-a)/2+2*e
     rIn_pos:=by dsimp [e];linarith
     rIn_lt_rOut:=by dsimp [e];linarith}
  refine ⟨f,⟨f.contDiff,f.hasCompactSupport,?_⟩,fun _=>⟨f.nonneg,f.le_one⟩,?_,?_⟩
  · intro x hx
    rw [f.tsupport_eq] at hx
    have hd:|x-c| ≤ (b-a)/2+2*e:=by simpa only [Metric.mem_closedBall,Real.dist_eq] using hx
    have hleft: -((b-a)/2+2*e) ≤ x-c:=(abs_le.mp hd).1
    change 1 < x
    dsimp [c,e] at hleft
    linarith
  · intro x hx
    apply f.one_of_mem_closedBall
    change dist x c ≤ (b-a)/2+e
    rw [Real.dist_eq,abs_le]
    dsimp [c,e]
    constructor <;>linarith [hx.1,hx.2]
  · intro x hx
    apply f.zero_of_le_dist
    change (b-a)/2+2*e ≤ dist x c
    rw [Real.dist_eq]
    have hle: c-x ≤ |x-c|:=by simpa only [neg_sub] using neg_le_abs (x-c)
    dsimp [c,e] at *
    linarith

/-- The literal exceptional multiplier is the already constructed actual
cosh coordinate, including its endpoint normalization. -/
lemma exceptionalMultiplier_coordinate (b:HuangBump) :
    ∃ C:WP.V5.Task2.CriticalMoving.HuangMultiplier,
      (∀ell,exceptionalMultiplier b ell=coordinate C (1/4-ell)) ∧
      C.endpoint=huangMultiplierA b := by
  have hcs:=bump_convolution_compact b
  obtain ⟨r,hr⟩:=hcs.isCompact.isBounded.subset_closedBall (0:ℝ)
  let L:ℝ:=max 1 r
  have hL:0 < L:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs:∀x,L < |x| → huangBumpConvolution b x=0:=by
    intro x hx
    by_contra hn
    have ht:x∈tsupport (huangBumpConvolution b):=subset_closure hn
    have hd:|x| ≤ r:=by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hr ht
    have hR:r ≤ L:=le_max_right _ _
    linarith
  let C:=bumpMultiplier b L hL hs (bump_convolution_integral_one b)
  exact ⟨C,fun _=>rfl,bumpMultiplier_endpoint b L hL hs (bump_convolution_integral_one b)⟩

/-- A nonnegative smooth majorant of the WHOLE positive prefix, with a genuine
strict subquarter cutoff. The test, its support and its unit values are proved
from the original b; no count, error or mean bound is a premise. -/
theorem prefix_smooth_test_between (b:HuangBump)(t u:ℝ)(ht:0 < t)
    (htu:t < u)(hu4:u < 1/4) :
    ∃ ψ:ℝ→ℝ,ExceptionalTest ψ ∧
      (∀x,0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀ell,0 ≤ ell → ell ≤ t → ψ (exceptionalMultiplier b ell)=1) ∧
      (∀ell,u < ell → ell < 1/4 → ψ (exceptionalMultiplier b ell)=0) := by
  obtain ⟨C,hC,_⟩:=exceptionalMultiplier_coordinate b
  have ht4:t < 1/4:=htu.trans hu4
  have hanti:StrictAntiOn (exceptionalMultiplier b) (Iic (1/4)):=by
    intro x hx y hy hxy
    change x ≤ (1/4:ℝ) at hx
    change y ≤ (1/4:ℝ) at hy
    rw [hC x,hC y]
    apply coordinate_strictMonoOn C
    · change 0 ≤ 1/4-y
      linarith [hy]
    · change 0 ≤ 1/4-x
      linarith [hx]
    · linarith
  have hq:1 < exceptionalMultiplier b u:=by
    rw [hC u]
    exact coordinate_gt_one C (by linarith)
  have hqa:exceptionalMultiplier b u < exceptionalMultiplier b t:=hanti ht4.le hu4.le htu
  have hab:exceptionalMultiplier b t ≤ exceptionalMultiplier b 0:=
    hanti.antitoneOn (by norm_num) ht4.le ht.le
  obtain ⟨ψ,hψ,hbounds,hone,hzero⟩:=interval_smooth_test
    (exceptionalMultiplier b u) (exceptionalMultiplier b t) (exceptionalMultiplier b 0) hq hqa hab
  refine ⟨ψ,hψ,hbounds,?_,?_⟩
  · intro ell he0 het
    apply hone
    constructor
    · exact hanti.antitoneOn (het.trans ht4.le) ht4.le het
    · exact hanti.antitoneOn (by norm_num) (het.trans ht4.le) he0
  · intro ell hell hell4
    exact hzero _ (hanti hu4.le hell4.le hell).le

/-- A convenient cutoff when no particular outer threshold is specified. -/
theorem exists_prefix_smooth_test (b:HuangBump)(t:ℝ)(ht:0 < t)(ht4:t < 1/4) :
    ∃ (ψ:ℝ→ℝ)(u:ℝ),t < u ∧ u < 1/4 ∧ ExceptionalTest ψ ∧
      (∀x,0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀ell,0 ≤ ell → ell ≤ t → ψ (exceptionalMultiplier b ell)=1) ∧
      (∀ell,u < ell → ell < 1/4 → ψ (exceptionalMultiplier b ell)=0) := by
  let u:ℝ:=(t+1/4)/2
  have htu:t < u:=by dsimp [u];linarith
  have hu4:u < 1/4:=by dsimp [u];linarith
  obtain ⟨ψ,hψ,hbounds,hone,hzero⟩:=prefix_smooth_test_between b t u ht htu hu4
  exact ⟨ψ,u,htu,hu4,hψ,hbounds,hone,hzero⟩

end WP.V5.Spectral.ActualPrefix
