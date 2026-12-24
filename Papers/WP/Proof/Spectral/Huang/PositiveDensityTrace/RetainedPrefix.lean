import Papers.WP.Proof.Spectral.Huang.Mean.FiniteSpectralSums
import Papers.WP.Proof.Spectral.Huang.ActualPrefix.MultiplierMajorant
import Papers.WP.Proof.Spectral.Huang.ActualPrefix.FinitePrefix
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalTestQuotient

/-! Actual finite eigenspace bookkeeping at ONE retained cutoff. No count
bound or desired mean is a spectral-record field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PositiveDensityTrace
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof DetectorProof
open MeasureTheory Polynomial Real Set Finset Filter
open ActualPrefix
open scoped _root_.Topology

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)

lemma retained_mass_nonneg (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (Q j : ℕ) : 0 ≤ retainedMass A B W S RH g n hs X L Q j :=
  integral_nonneg (fun _ => Complex.normSq_nonneg _)

/-- The original positive prefix count is at most twice the ACTUAL
compressed smooth trace, once the retained mass on that prefix is at least1/2.
The outer finite spectral window preserves every residual multiplicity. -/
theorem count_le_twice_retained_trace (b : HuangBump) (L t u : ℝ)
    (hL : 1 ≤ L) (ht : 0 < t) (htu : t < u) (hu : u < 1/4)
    (psi : ℝ → ℝ) (hpsi : ∀ x, 0 ≤ psi x)
    (hone : ∀ ell : ℝ, 0 < ell → ell ≤ t → psi (exceptionalMultiplier b ell)=1)
    (hzero : ∀ ell : ℝ, u < ell → ell < 1/4 → psi (exceptionalMultiplier b ell)=0)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    (hdecay : exp (-(2*sqrt (1/4-t)*L)*(Q : ℝ)) ≤ 1/2)
    (X : G.Moduli g n (fun _ => 0)) :
    (huangPositiveCount S X t : ℝ) ≤ 2*smoothRemovedTrace A B W S RH g n
      (by unfold WP.Stable;omega) X b L Q psi := by
  have ht4 : t < 1/4 := htu.trans hu
  let ft := (RH.finite_below g n X t ht4).toFinset
  let fu := (RH.finite_below g n X u hu).toFinset
  have hsub : ft ⊆ fu := by
    intro j hj
    obtain ⟨ell,he,hel⟩ := (Set.Finite.mem_toFinset _).mp hj
    exact (Set.Finite.mem_toFinset _).mpr ⟨ell,he,hel.trans htu.le⟩
  have hsumlo : (huangPositiveCount S X t : ℝ)*(1/2) ≤
      ∑ j∈ft, exceptionalTerm S b X psi j*retainedMass A B W S RH g n
        (by unfold WP.Stable;omega) X L Q j := by
    have hc : (∑ _j∈ft, (1/2 : ℝ))=(huangPositiveCount S X t : ℝ)*(1/2) := by
      simp only [sum_const,nsmul_eq_mul,huangPositiveCount,Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ (RH.finite_below g n X t ht4),ft]
    rw [← hc]
    apply sum_le_sum
    intro j hj
    obtain ⟨ell,he,hel⟩ := (Set.Finite.mem_toFinset _).mp hj
    have hp := S.positive X j ell he
    have hm := eigen_retained_mass G H A B W S RH g n Q hg hn hQ X L (1/4-t) ell hL
      (by linarith) (by linarith) j he (by linarith)
    have hterm : exceptionalTerm S b X psi j=1 := by
      simp only [exceptionalTerm,he,ite_eq_left (show 0 < ell ∧ ell < 1/4 from ⟨hp,hel.trans_lt ht4⟩)]
      exact hone ell hp hel
    rw [hterm,one_mul]
    linarith [hm.2.2]
  have hsum : (∑ j∈ft, exceptionalTerm S b X psi j*retainedMass A B W S RH g n
      (by unfold WP.Stable;omega) X L Q j) ≤
      ∑ j∈fu, exceptionalTerm S b X psi j*retainedMass A B W S RH g n
        (by unfold WP.Stable;omega) X L Q j := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro j _hj _hjt
    exact mul_nonneg (exceptionalTerm_nonneg S b X psi hpsi j)
      (retained_mass_nonneg G H A B W S RH g n _ X L Q j)
  rw [smoothRemovedTrace_eq_finite_sum A B W S RH g n _ X b L Q psi u hu (fun ell _hp hell hule => hzero ell hule hell)]
  linarith

/-- ONE actual truncation degree before ALL surfaces and cusp counts. -/
theorem exists_retained_prefix_degree (L t : ℝ) (hL : 1 ≤ L) (ht : 0 < t) (ht4 : t < 1/4) :
    ∃ Q0 : ℕ, 1 ≤ Q0 ∧ ∀ Q : ℕ, Q0 ≤ Q →
      exp (-(2*sqrt (1/4-t)*L)*(Q : ℝ)) ≤ 1/2 := by
  have hc : 0 < 2*sqrt (1/4-t)*L := mul_pos
    (mul_pos (by norm_num) (sqrt_pos.mpr (by linarith))) (by linarith)
  have htend : Tendsto (fun Q : ℕ => exp (-(2*sqrt (1/4-t)*L)*(Q : ℝ))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    convert h using 1
    funext Q
    congr 1
    ring
  obtain ⟨Q0,hQ0⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 (1/2) (by norm_num))
  refine ⟨max Q0 1,le_max_right _ _,?_⟩
  intro Q hQ
  exact (hQ0 Q ((le_max_left _ _).trans hQ)).le

end WP.V5.Spectral.PositiveDensityTrace
