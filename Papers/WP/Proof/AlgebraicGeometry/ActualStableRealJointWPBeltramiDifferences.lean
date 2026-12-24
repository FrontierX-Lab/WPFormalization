import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiScan

/-! Analytic variation of differences at fixed ordinary points from L² weak derivatives. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric

def direction (v : ℂ) (p q : Plane) : Plane :=
  (v / 2) • p + (conj v / 2) • q

theorem direction_ae (v : ℂ) {p q : Plane} {f : ℂ → ℂ}
    (hp : p =ᵐ[volume] dz f) (hq : q =ᵐ[volume] dbar f) :
    direction v p q =ᵐ[volume] fun z => fderiv ℝ f z v := by
  filter_upwards [hp, hq, Lp.coeFn_smul (v / 2) p, Lp.coeFn_smul (conj v / 2) q,
    Lp.coeFn_add ((v / 2) • p) ((conj v / 2) • q)] with z h k h' k' he
  rw [direction, he, Pi.add_apply, h', k', Pi.smul_apply, Pi.smul_apply, h, k, dz, dbar,
    smul_eq_mul, smul_eq_mul]
  have hv : v = v.re • (1 : ℂ) + v.im • I := by simp
  have ht := congrArg (fderiv ℝ f z) hv
  rw [map_add, map_smul, map_smul, real_smul, real_smul] at ht
  rw [ht]
  conv_lhs => rw [← re_add_im v, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
  linear_combination -((v.im : ℂ) * fderiv ℝ f z I) * I_sq

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {p q : E → Plane} {f : E → ℂ → ℂ} {a b : ℂ} {r : ℝ}

theorem difference (hr : 0 < r) (hp : AnalyticAt ℝ p x) (hq : AnalyticAt ℝ q x)
    (hd : ∀ᶠ y in 𝓝 x, (p y =ᵐ[volume] dz (f y)) ∧ (q y =ᵐ[volume] dbar (f y)))
    (h : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) r,
      ContDiffAt ℝ 1 (f y) (line a b t + z))
    (ha : ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (fun z => f y (a + z)) (closedBall 0 r))
    (hb : ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (fun z => f y (b + z)) (closedBall 0 r)) :
    AnalyticAt ℝ (fun y => f y b - f y a) x := by
  let m := volume.real (ball (0 : ℂ) r)
  have hm : 0 < m := ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  have he : AnalyticAt ℝ (fun y => direction (b - a) (p y) (q y)) x := by
    let T (c : ℂ) := (c • (ContinuousLinearMap.id ℂ Plane)).restrictScalars ℝ
    exact (((T ((b-a)/2)).analyticAt _).comp hp).add
      (((T (conj (b-a)/2)).analyticAt _).comp hq)
  have hl := ((m⁻¹ • (scan r a b).restrictScalars ℝ).analyticAt _).comp he
  apply hl.congr
  filter_upwards [hd, h, ha, hb] with y hy hy' h₁ h₂
  change m⁻¹ • scan r a b (direction (b - a) (p y) (q y)) = _
  rw [scan_difference _ (direction_ae _ hy.1 hy.2) hy' h₁ h₂]
  exact inv_smul_smul₀ hm.ne' _

end WP.Analysis.PlanarRegularity.Beltrami
