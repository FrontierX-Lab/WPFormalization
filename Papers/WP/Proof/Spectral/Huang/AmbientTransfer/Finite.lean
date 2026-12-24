import Papers.WP.Proof.Spectral.Huang.AmbientSource.Trace
import Papers.WP.Proof.Spectral.Huang.Mean.FiniteSpectralSums

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AmbientTransfer
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.AmbientSpectral CriticalMeanProof Set MeasureTheory Finset
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
 {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
 {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
 (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)

theorem exceptionalStatistic_eq_finite_sum (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (ψ : ℝ→ℝ) (t : ℝ) (ht : t<1/4)
    (hw : ∀ell:ℝ,0<ell → ell<1/4 → t<ell → ψ (exceptionalMultiplier b ell)=0) :
    exceptionalStatistic S b X ψ =
      ∑j∈(R.finite_below g n X t ht).toFinset, exceptionalTerm S b X ψ j := by
  apply tsum_eq_sum
  intro j hj
  exact exceptionalTerm_zero_outside S b X ψ t hw j
    (by simpa only [Set.Finite.mem_toFinset] using hj)

theorem smoothRemovedTrace_eq_finite_sum (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (b : HuangBump) (L : ℝ) (Q : ℕ)
    (ψ : ℝ→ℝ) (t : ℝ) (ht : t<1/4)
    (hw : ∀ell:ℝ,0<ell → ell<1/4 → t<ell → ψ (exceptionalMultiplier b ell)=0) :
    WP.V5.AmbientSpectral.smoothRemovedTrace A B W S R g n hs X b L Q ψ =
      ∑j∈(R.finite_below g n X t ht).toFinset,
        exceptionalTerm S b X ψ j * WP.V5.AmbientSpectral.retainedMass A B W R g n hs X L Q j := by
  apply tsum_eq_sum
  intro j hj
  rw [exceptionalTerm_zero_outside S b X ψ t hw j
    (by simpa only [Set.Finite.mem_toFinset] using hj),zero_mul]

end WP.V5.AmbientTransfer
