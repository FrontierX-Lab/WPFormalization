import Papers.WP.Proof.Spectral.Funnel.ZetaIntegralSplit.Near
import Papers.WP.Proof.Spectral.Funnel.ZetaIntegralSplit.Tail
import Papers.WP.Proof.Spectral.Funnel.IntegratedAnalytic.Source

/-! The original actual source split A=M_S+H. The analytic remainder is
constructed from the true local pinching error and full long-waist tail. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ZetaSplit
open WP WP.External WP.V5.Spectral ModelZeta ZetaRegularization
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open MeasureTheory Set Complex IntegratedAnalytic FunnelLaplace FunnelWaistBorel
open scoped _root_.Topology

def modelIntegrand (z : ℂ) (s : ℝ) : ℂ :=
  (waistWeight s : ℂ) * ((2 * z - 1) / spectralFactor s z)

def modelIntegral (S : ℝ) (z : ℂ) : ℂ := ∫ s in Ioc (0 : ℝ) S, modelIntegrand z s

def splitRemainder (Z : Waist → ℂ → ℂ) (S : ℝ) (z : ℂ) : ℂ :=
  nearRemainder Z S z + tailRemainder S z

section Slices
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : WP.External.HyperbolicPacking.AmbientRealization H}
    {hc : WP.V5.Local.Joint.CompleteAmbient A}
    {Bsrc : WP.V5.Local.Joint.SourceBundle A hc}
    {Wsrc : ClassicalWPSource Bsrc} (D : ClassicalBorderedSlices Wsrc)
    (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
include D F hZ


lemma actual_zeta_integrand_near_identity_of_slices (z : ℂ) (hz : 1 < z.re)
    (s : ℝ) (hs : 0 < s) :
    zetaIntegrand Z z s = modelIntegrand z s + nearIntegrand Z z s := by
  have hzr : 1 / 2 < z.re := by linarith
  have hd : modelExponent s < 1 :=
    (hecke_exponent_estimates.2.2.2.1 _
      (FunnelPingPongProof.source_waist_parameter_gt_two s hs)).2
  have hne : z ≠ (modelExponent s : ℂ) := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.ofReal_re] at hh
    linarith
  have he := (source_actual_zeta_regularization_complete_of_slices D F Z hZ).1
    ⟨s, hs⟩ |>.2 z hzr hne
  simp only [zetaIntegrand, modelIntegrand, nearIntegrand,
    ite_eq_left hzr, ite_eq_left hs, errorExtension, dite_eq_left hs]
  rw [he]
  ring
lemma model_integrand_integrable_of_slices (S : ℝ) (hS : 0 < S) (z : ℂ) (hz : 1 < z.re) :
    IntegrableOn (modelIntegrand z) (Ioc 0 S) := by
  have hA : IntegrableOn (zetaIntegrand Z z) (Ioc 0 S) :=
    (actual_A_absolutely_integrable Z hZ z hz).mono_set Ioc_subset_Ioi_self
  have hn := near_integrand_integrable_of_slices D F Z hZ S hS z (by change 1 / 2 < z.re; linarith)
  apply (hA.sub hn).congr_fun _ measurableSet_Ioc
  intro s hs
  have he := actual_zeta_integrand_near_identity_of_slices D F Z hZ z hz s hs.1
  change zetaIntegrand Z z s - nearIntegrand Z z s = modelIntegrand z s
  rw [he]
  ring

/-- Exact original A=M_S+H. For EACH sigma0>1/2, the cutoff and actual H
are constructed, with a HOLomorphic domain Re>a strictly larger than the
entire closed half-plane Re>=sigma0. Initially equality is Re>1. -/
theorem source_actual_zeta_integral_split_of_slices (sigma0 : ℝ) (hsigma : 1 / 2 < sigma0) :
    ∃ a S : ℝ, 1 / 2 < a ∧ a < sigma0 ∧ a < 1 ∧ 0 < S ∧
      AnalyticOnNhd ℂ (splitRemainder Z S) (rightHalfPlane a) ∧
      ∀ z : ℂ, 1 < z.re → IntegrableOn (modelIntegrand z) (Ioc 0 S) ∧
        actualA Z z = modelIntegral S z + splitRemainder Z S z := by
  obtain ⟨a, ha, hamin⟩ := exists_between (show (1 / 2 : ℝ) < min sigma0 1 from lt_min hsigma (by norm_num))
  have hasigma : a < sigma0 := hamin.trans_le (min_le_left _ _)
  have haone : a < 1 := hamin.trans_le (min_le_right _ _)
  obtain ⟨S, hS, htail, _hti⟩ := actual_large_waist_tail_analytic a ha
  have hsub : rightHalfPlane a ⊆ rightHalfPlane (1 / 2) := by intro z hz; exact ha.trans hz
  refine ⟨a, S, ha, hasigma, haone, hS,
    ((near_remainder_analytic_of_slices D F Z hZ S hS).mono hsub).add htail, ?_⟩
  intro z hz
  have hmodel := model_integrand_integrable_of_slices D F Z hZ S hS z hz
  have hnear := near_integrand_integrable_of_slices D F Z hZ S hS z (by change 1 / 2 < z.re; linarith)
  have hA := actual_A_absolutely_integrable Z hZ z hz
  have hnearA : IntegrableOn (zetaIntegrand Z z) (Ioc 0 S) := hA.mono_set Ioc_subset_Ioi_self
  have hfarA := hA.mono_set (Ioi_subset_Ioi hS.le)
  have hfarEq : (∫ s in Ioi S, zetaIntegrand Z z s) = tailRemainder S z := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    rw [zeta_integrand_eq_orbital Z hZ z hz]
    exact (ite_eq_left hs).symm
  have hnearEq : (∫ s in Ioc 0 S, zetaIntegrand Z z s) =
      modelIntegral S z + nearRemainder Z S z := by
    change _ = (∫ s in Ioc 0 S, modelIntegrand z s) + ∫ s in Ioc 0 S, nearIntegrand Z z s
    rw [← integral_add hmodel hnear]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact actual_zeta_integrand_near_identity_of_slices D F Z hZ z hz s hs.1
  have hu : Ioc (0 : ℝ) S ∪ Ioi S = Ioi 0 := by
    ext s
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hS.trans h
    · intro hs
      by_cases h : s ≤ S
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hd : Disjoint (Ioc (0 : ℝ) S) (Ioi S) := by
    apply disjoint_left.mpr
    intro s hs ht
    exact not_lt_of_ge hs.2 ht
  refine ⟨hmodel, ?_⟩
  unfold actualA
  rw [← hu, setIntegral_union hd measurableSet_Ioi hnearA hfarA, hnearEq, hfarEq]
  change modelIntegral S z + nearRemainder Z S z + tailRemainder S z = _
  exact add_assoc _ _ _

end Slices

section Compatibility
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
  (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
include G H A Bsrc Wsrc Dsrc F hZ

lemma actual_zeta_integrand_near_identity (z : ℂ) (hz : 1 < z.re)
    (s : ℝ) (hs : 0 < s) :
    zetaIntegrand Z z s = modelIntegrand z s + nearIntegrand Z z s :=
  actual_zeta_integrand_near_identity_of_slices Dsrc.slices F Z hZ z hz s hs

lemma model_integrand_integrable (S : ℝ) (hS : 0 < S) (z : ℂ) (hz : 1 < z.re) :
    IntegrableOn (modelIntegrand z) (Ioc 0 S) :=
  model_integrand_integrable_of_slices Dsrc.slices F Z hZ S hS z hz

theorem source_actual_zeta_integral_split (sigma0 : ℝ) (hsigma : 1 / 2 < sigma0) :
    ∃ a S : ℝ, 1 / 2 < a ∧ a < sigma0 ∧ a < 1 ∧ 0 < S ∧
      AnalyticOnNhd ℂ (splitRemainder Z S) (rightHalfPlane a) ∧
      ∀ z : ℂ, 1 < z.re → IntegrableOn (modelIntegrand z) (Ioc 0 S) ∧
        actualA Z z = modelIntegral S z + splitRemainder Z S z :=
  source_actual_zeta_integral_split_of_slices Dsrc.slices F Z hZ sigma0 hsigma

end Compatibility

end WP.V5.Spectral.ZetaSplit
