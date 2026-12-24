import Papers.WP.Proof.Spectral.Huang.AmbientTransfer.Retained
import Papers.WP.Proof.Spectral.Huang.AmbientTransfer.Finite

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AmbientTransfer
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Spectral WP.V5.AmbientSpectral Set MeasureTheory Real Finset CriticalMeanProof
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) {hc : CompleteAmbient A}
  (B : WP.V5.Local.Joint.SourceBundle A hc)
  (W : WP.V5.Local.WPSource.ClassicalWPSource B) (S : SpectralGeometry H)
  (R : AmbientSpectralRealization A S)

/-- Actual unweighting inequality from finite spectral sums. The count on the
right is the full actual count, including residual multiplicities. -/
theorem actual_retained_trace_loss_all_genus (g n : ℕ) (hs:WP.Stable g n) (hn:1≤n) (Q:ℕ) (hQ : 1≤ Q)
    (X : G.Moduli g n (fun _=>0)) (b : HuangBump) (L ε F : ℝ) (hL : 1≤ L)
    (hε : 0<ε) (hF : 0≤ F) (ψ : ℝ → ℝ)
    (hψ : ∀ x : ℝ, |ψ x|≤ F)
    (hw : ∀ ell : ℝ, 0< ell → ell<1/4 → 1/4-ε< ell → ψ (exceptionalMultiplier b ell)=0) :
    |exceptionalStatistic S b X ψ-
      WP.V5.AmbientSpectral.smoothRemovedTrace A B W S R g n hs X b L Q ψ| ≤
        F*exp (-(2*sqrt ε*L)*(Q:ℝ))*(huangPositiveCount S X (1/4-ε):ℝ) := by
  have ht : 1/4-ε<(1/4:ℝ) := by linarith
  let hf := R.finite_below g n X (1/4-ε) ht
  rw [WP.V5.AmbientTransfer.exceptionalStatistic_eq_finite_sum A S R b X ψ (1/4-ε) ht hw,
    WP.V5.AmbientTransfer.smoothRemovedTrace_eq_finite_sum A B W S R g n _ X b L Q ψ (1/4-ε) ht hw,
    ←sum_sub_distrib]
  calc
    _ ≤ ∑ j∈hf.toFinset, |exceptionalTerm S b X ψ j-
        exceptionalTerm S b X ψ j*WP.V5.AmbientSpectral.retainedMass A B W R g n _ X L Q j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈hf.toFinset, F*exp (-(2*sqrt ε*L)*(Q:ℝ)) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨ell,he,hel⟩ := (Set.Finite.mem_toFinset hf).mp hj
      have hp := S.positive X j ell he
      have hell : ell<1/4 := hel.trans_lt ht
      have hm := enumerated_retained_mass A B W S R g n hs hn Q hQ X L ε ell hL hε j he hel
      have hterm : exceptionalTerm S b X ψ j=ψ (exceptionalMultiplier b ell) := by
        simp only [exceptionalTerm,he,ite_eq_left (show 0< ell ∧ ell<1/4 from ⟨hp,hell⟩)]
      rw [hterm,show ψ (exceptionalMultiplier b ell)-ψ (exceptionalMultiplier b ell)*
        WP.V5.AmbientSpectral.retainedMass A B W R g n _ X L Q j = ψ (exceptionalMultiplier b ell)*
          (1-WP.V5.AmbientSpectral.retainedMass A B W R g n _ X L Q j) by ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr hm.2.1)]
      exact mul_le_mul (hψ _) hm.2.2 (sub_nonneg.mpr hm.2.1) hF
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,huangPositiveCount,Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ hf]
      ring

end WP.V5.AmbientTransfer
