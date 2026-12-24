import Papers.WP.Proof.Spectral.Huang.ModelDistribution.TailBeyond
import Papers.WP.Proof.Spectral.Funnel.ZetaIntegralSplit.Complete

/-! The ACTUAL A=M_S+H split with a derived cutoff beyond any requested
physical waist. All source quantities remain the original ones. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ModelDistribution
open WP WP.External WP.V5.Spectral ModelZeta ZetaRegularization ZetaSplit
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open MeasureTheory Set Complex IntegratedAnalytic FunnelLaplace FunnelWaistBorel
open scoped _root_.Topology
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
  (F : SchulzeExact.NormalSourceFamily) (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
include G H A Bsrc Wsrc Dsrc F hZ

/-- Exact original A=M_S+H. For EACH sigma0>1/2, the cutoff and actual H
are constructed, with a HOLomorphic domain Re>a strictly larger than the
entire closed half-plane Re>=sigma0. Initially equality is Re>1. -/
theorem source_actual_zeta_integral_split_beyond (sigma0 : ℝ) (hsigma : 1 / 2 < sigma0) (Smin : ℝ) :
    ∃ a S : ℝ, 1 / 2 < a ∧ a < sigma0 ∧ a < 1 ∧ Smin ≤ S ∧ 0 < S ∧
      AnalyticOnNhd ℂ (splitRemainder Z S) (rightHalfPlane a) ∧
      ∀ z : ℂ, 1 < z.re → IntegrableOn (modelIntegrand z) (Ioc 0 S) ∧
        actualA Z z = modelIntegral S z + splitRemainder Z S z := by
  obtain ⟨a, ha, hamin⟩ := exists_between (show (1 / 2 : ℝ) < min sigma0 1 from lt_min hsigma (by norm_num))
  have hasigma : a < sigma0 := hamin.trans_le (min_le_left _ _)
  have haone : a < 1 := hamin.trans_le (min_le_right _ _)
  obtain ⟨S, hSmin, hS, htail, _hti⟩ := actual_large_waist_tail_beyond a ha Smin
  have hsub : rightHalfPlane a ⊆ rightHalfPlane (1 / 2) := by intro z hz; exact ha.trans hz
  refine ⟨a, S, ha, hasigma, haone, hSmin, hS,
    ((near_remainder_analytic G H A Bsrc Wsrc Dsrc F Z hZ S hS).mono hsub).add htail, ?_⟩
  intro z hz
  have hmodel := model_integrand_integrable G H A Bsrc Wsrc Dsrc F Z hZ S hS z hz
  have hnear := near_integrand_integrable G H A Bsrc Wsrc Dsrc F Z hZ S hS z (by change 1 / 2 < z.re; linarith)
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
    exact actual_zeta_integrand_near_identity G H A Bsrc Wsrc Dsrc F Z hZ z hz s hs.1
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

end WP.V5.Spectral.ModelDistribution
