import Papers.WP.Proof.Spectral.Huang.ActualResolvent.GeometricJets

/-! The full actual weighted Cauchy resolvent is the limit of its literal
polynomial moments. The j=1 term is retained, with coefficient T₂(1)/v. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualResolvent
open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving MeasureTheory Set Filter
open scoped _root_.Topology Distributions

lemma geometric_jet_eventually (a v : ℝ) (ha : 1 ≤ a) (hv : a < v)
    (R : ℝ → ℝ) (hR : ∀ x ∈ Icc 0 a, R =ᶠ[𝓝 x] (fun y => 1/(v-y)))
    (m : ℕ) (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ N : ℕ in atTop, JetBound m a (fun x => geometricPartial v N x-R x) eps := by
  have hall : ∀ j ∈ Finset.range (m+1), ∀ᶠ N : ℕ in atTop,
      ∀ x ∈ Icc 0 a, |iteratedDeriv j (geometricPartial v N) x-iteratedDeriv j R x| < eps := by
    intro j _hj
    have hu := geometric_partial_tendstoUniformlyOn_jet a v ha hv j
    have hh := (Metric.tendstoUniformlyOn_iff.mp hu) eps heps
    filter_upwards [hh] with N hN x hx
    rw [(hR x hx).iteratedDeriv_eq j]
    simpa only [Real.dist_eq, abs_sub_comm] using hN x hx
  filter_upwards [(Finset.eventually_all _).mpr hall] with N hN
  refine ⟨heps.le, ?_⟩
  intro j hj x hx
  rw [iteratedDeriv_fun_sub (by unfold geometricPartial; fun_prop) (by
    have hxv : v-x ≠ 0 := by linarith [hx.2]
    have hq : ContDiffAt ℝ j (fun y : ℝ => 1/(v-y)) x :=
      contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) hxv
    exact hq.congr_of_eventuallyEq (hR x hx))]
  exact (hN j (Finset.mem_range.mpr (by omega)) x hx).le

/-- Only the already characterized finite-order continuity of E is used;
there is no desired resolvent or approximation field. -/
theorem actual_extension_geometric_tendsto {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {b : HuangBump} (E : ActualWeightedExtension G H A b)
    (n : ℕ) (hn : 1 ≤ n) (v : ℝ) (hv : huangMultiplierA b < v)
    (R : ℝ → ℝ) (hRs : ContDiff ℝ (⊤ : ℕ∞) R)
    (hR : ∀ x ∈ Icc 0 (huangMultiplierA b), R =ᶠ[𝓝 x] (fun y => 1/(v-y))) :
    Tendsto (fun N => E.functional n (geometricPartial v N)) atTop (𝓝 (E.functional n R)) := by
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  let K : ℝ := E.normConstant*(n+1:ℝ)^2
  have hK : 0 ≤ K := mul_nonneg E.normConstant_nonneg (sq_nonneg _)
  have hK1 : 0 < K+1 := by linarith
  have hd : 0 < eps/(K+1) := div_pos heps hK1
  have hj := geometric_jet_eventually (huangMultiplierA b) v (bump_multiplier_gt_one b).le hv R hR
    (2*E.exponent+2) (eps/(K+1)) hd
  filter_upwards [hj] with N hN
  have hc := E.continuity n hn (geometricPartial v N) R (eps/(K+1))
    (by unfold geometricPartial; fun_prop) hRs hN
  rw [Real.dist_eq]
  refine hc.trans_lt ?_
  change K*(eps/(K+1)) < eps
  calc
    K*(eps/(K+1)) < (K+1)*(eps/(K+1)) := mul_lt_mul_of_pos_right (by linarith) hd
    _ = eps := mul_div_cancel₀ eps hK1.ne'

lemma actual_extension_geometric_sum {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
    (E : ActualWeightedExtension G H A b) (n : ℕ) (hn : 1 ≤ n) (v : ℝ) (N : ℕ) :
    E.functional n (geometricPartial v N) =
      ∑ k ∈ Finset.range N, E.functional n (fun x : ℝ => x^k)/v^(k+1) := by
  have hs (S : Finset ℕ) : E.functional n (fun x : ℝ => ∑ k ∈ S, x^k/v^(k+1)) =
      ∑ k ∈ S, E.functional n (fun x : ℝ => x^k)/v^(k+1) := by
    induction S using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using ActualResponse.actual_extension_zero G H A B W D b E n hn
    | @insert k S hk ih =>
        simp only [Finset.sum_insert hk]
        rw [ActualDistribution.actual_extension_add G H A B W D b E n hn
          (fun x : ℝ => x^k/v^(k+1)) (fun x : ℝ => ∑ l ∈ S, x^l/v^(l+1))
          (by fun_prop) (by fun_prop), ih]
        have hh := ActualDistribution.actual_extension_const_mul G H A B W D b E n hn
          (1/v^(k+1)) (fun x : ℝ => x^k) (by fun_prop)
        have hf : (fun x : ℝ => x^k/v^(k+1)) = (fun x : ℝ => (1/v^(k+1))*x^k) := by
          funext x; ring
        rw [hf, hh]
        ring
  exact hs (Finset.range N)

/-- The complete weighted Laurent series begins at j=1. It never asserts
T₂(1)=0 and introduces no zero-convolution Dirac convention. -/
theorem actual_cauchy_geometric_series {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)
    (E : ActualWeightedExtension G H A b) (T : ComplexDistribution)
    (hT : ∀ phi : RealTest, T phi =
      ((E.functional 3 phi-2*E.functional 2 phi+E.functional 1 phi : ℝ) : ℂ))
    (hc : IsCompact (Distribution.dsupport (fun phi : RealTest => T phi)))
    (hs : Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b))
    (C : ℂ → ℂ) (hC : CauchyRepresentation T C) (v : ℝ) (hv : huangMultiplierA b < v) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      (((E.functional 3 (fun x : ℝ => x^k)-2*E.functional 2 (fun x : ℝ => x^k)+
          E.functional 1 (fun x : ℝ => x^k) : ℝ) : ℂ)/(v : ℂ)^(k+1)))
      atTop (𝓝 (C (v : ℂ))) := by
  obtain ⟨chi, R, U, hU, hIU, hone, hR, hval⟩ := cauchy_value_real_resolvent T hc C hC
    (huangMultiplierA b) v (by linarith [bump_multiplier_gt_one b]) hv hs
  have hnear (x : ℝ) (hx : x ∈ Icc 0 (huangMultiplierA b)) :
      (R : ℝ → ℝ) =ᶠ[𝓝 x] (fun y => 1/(v-y)) := by
    filter_upwards [hU.mem_nhds (hIU hx)] with y hy
    rw [hR, hone y hy]
  have hlim (n : ℕ) (hn : 1 ≤ n) := actual_extension_geometric_tendsto E n hn v hv R R.contDiff hnear
  have hh := ((hlim 3 (by decide)).sub ((hlim 2 (by decide)).const_mul 2)).add (hlim 1 le_rfl)
  have hhC := Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  rw [← hT, ← hval] at hhC
  convert hhC using 1
  funext N
  simp only [Function.comp_apply, actual_extension_geometric_sum G H A B W D b E 3 (by decide),
    actual_extension_geometric_sum G H A B W D b E 2 (by decide),
    actual_extension_geometric_sum G H A B W D b E 1 le_rfl,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _hk
  ring

end WP.V5.Spectral.ActualResolvent
