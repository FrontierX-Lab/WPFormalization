import Papers.WP.Proof.Spectral.Huang.AmbientFiniteQ.Source
import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.ContinuousTransfer

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AmbientPhysical
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.AmbientSpectral
open CriticalMeanProof PositiveDensityLimit PhysicalEnergy Set MeasureTheory
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
include RH in
lemma actual_exceptional_terms_summable (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (psi : ℝ → ℝ) (hpsi : ExceptionalTest psi) :
    Summable (exceptionalTerm S b X psi) := by
  obtain ⟨eps,_F,_heps,heps4,_hF,_hb,hw⟩ := MultiplierWindow.multiplier_test_window_proved b
    (testQuotient psi) (testQuotient_exceptional psi hpsi)
  apply summable_of_ne_finset_zero (s := (RH.finite_below g n X (1/4-eps) (by linarith)).toFinset)
  intro j hj
  apply exceptionalTerm_zero_outside S b X psi (1/4-eps) ?_ j
    (by simpa only [Set.Finite.mem_toFinset] using hj)
  intro ell hp hq he
  have h := (hw ell hp hq).2 he
  have hc := congrFun (testQuotient_cancel psi hpsi) (exceptionalMultiplier b ell)
  exact hc.symm.trans h

include RH in
lemma actual_exceptional_statistic_add (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (phi chi : MultiplierTest) :
    exceptionalStatistic S b X (phi+chi)=exceptionalStatistic S b X phi+exceptionalStatistic S b X chi := by
  have ht : exceptionalTerm S b X (phi+chi)=fun j => exceptionalTerm S b X phi j+exceptionalTerm S b X chi j := by
    funext j
    unfold exceptionalTerm
    cases S.positiveEigenvalue X j with
    | none => simp
    | some ell =>
        change (if 0<ell ∧ ell<1/4 then (phi+chi : ℝ → ℝ) (exceptionalMultiplier b ell) else 0)=
          (if 0<ell ∧ ell<1/4 then phi (exceptionalMultiplier b ell) else 0)+
          (if 0<ell ∧ ell<1/4 then chi (exceptionalMultiplier b ell) else 0)
        split_ifs
        · rfl
        · exact (zero_add (0 : ℝ)).symm
  rw [exceptionalStatistic,ht]
  exact Summable.tsum_add (actual_exceptional_terms_summable A S RH b X phi (multiplier_test_exceptional phi))
    (actual_exceptional_terms_summable A S RH b X chi (multiplier_test_exceptional chi))

include RH in
lemma spectral_weighted_approximation_bound (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (chi : SmoothRayTest) (F phi : ℝ → ℝ) (eps : ℝ)
    (hprod : ∀ x : ℝ,chi x*F x=F x)
    (herror : ∀ x : ℝ,|phi x-F x|≤ eps*chi x) :
    |exceptionalStatistic S b X phi-exceptionalStatistic S b X F|≤ eps*exceptionalStatistic S b X chi := by
  obtain ⟨t,ht,hchi⟩ := smooth_cutoff_finite_window b chi
  have hF : ∀ E : ℝ,0< E → E<1/4 → t< E → F (exceptionalMultiplier b E)=0 := by
    intro E hp hq he
    have h := hprod (exceptionalMultiplier b E)
    rw [hchi E hp hq he,zero_mul] at h
    exact h.symm
  have hphi : ∀ E : ℝ,0< E → E<1/4 → t< E → phi (exceptionalMultiplier b E)=0 := by
    intro E hp hq he
    have h := herror (exceptionalMultiplier b E)
    rw [hF E hp hq he,hchi E hp hq he,sub_zero,mul_zero] at h
    exact abs_nonpos_iff.mp h
  rw [WP.V5.AmbientTransfer.exceptionalStatistic_eq_finite_sum A S RH b X phi t ht hphi,
    WP.V5.AmbientTransfer.exceptionalStatistic_eq_finite_sum A S RH b X F t ht hF,
    WP.V5.AmbientTransfer.exceptionalStatistic_eq_finite_sum A S RH b X chi t ht hchi,
    ←Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _hj
  unfold exceptionalTerm
  cases he : S.positiveEigenvalue X j with
  | none => simpa only [sub_self,abs_zero,mul_zero] using (le_refl (0 : ℝ))
  | some E =>
      change |(if 0< E ∧ E<1/4 then phi (exceptionalMultiplier b E) else 0)-
        (if 0< E ∧ E<1/4 then F (exceptionalMultiplier b E) else 0)|≤
        eps*(if 0< E ∧ E<1/4 then chi (exceptionalMultiplier b E) else 0)
      split_ifs
      · exact herror _
      · simpa only [sub_self,abs_zero,mul_zero] using (le_refl (0 : ℝ))


end WP.V5.AmbientPhysical
