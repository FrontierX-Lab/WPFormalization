import Papers.WP.Proof.Spectral.Huang.Classical.SmoothCompressionClassical
import Mathlib.Data.Set.Card

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.CriticalMeanProof
open WP.External Set MeasureTheory Real Finset

lemma exceptionalTerm_zero_outside {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H) (b : HuangBump)
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (ψ : ℝ → ℝ) (t : ℝ)
    (hw : ∀ ell : ℝ, 0<ell → ell<1/4 → t<ell → ψ (exceptionalMultiplier b ell)=0)
    (j : ℕ) (hj : j∉{j : ℕ | ∃ ell : ℝ, S.positiveEigenvalue X j=some ell ∧ ell≤t}) :
    exceptionalTerm S b X ψ j=0 := by
  cases he : S.positiveEigenvalue X j with
  | none => simp [exceptionalTerm,he]
  | some ell =>
    by_cases h : 0<ell ∧ ell<1/4
    · have ht : t<ell := lt_of_not_ge (fun hh => hj ⟨ell,he,hh⟩)
      simp only [exceptionalTerm,he,ite_eq_left h]
      exact hw ell h.1 h.2 ht
    · simp only [exceptionalTerm,he,ite_eq_right h]

lemma exceptionalStatistic_eq_finite_sum {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (ψ : ℝ → ℝ) (t : ℝ) (ht : t<1/4)
    (hw : ∀ ell : ℝ, 0<ell → ell<1/4 → t<ell → ψ (exceptionalMultiplier b ell)=0) :
    exceptionalStatistic S b X ψ =
      ∑ j∈(R.finite_below g n X t ht).toFinset, exceptionalTerm S b X ψ j := by
  apply tsum_eq_sum
  intro j hj
  exact exceptionalTerm_zero_outside S b X ψ t hw j (by simpa only [Set.Finite.mem_toFinset] using hj)

lemma exceptional_terms_summable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (ψ : ℝ → ℝ) (t : ℝ) (ht : t<1/4)
    (hw : ∀ ell : ℝ, 0<ell → ell<1/4 → t<ell → ψ (exceptionalMultiplier b ell)=0) :
    Summable (exceptionalTerm S b X ψ) := by
  apply summable_of_ne_finset_zero (s := (R.finite_below g n X t ht).toFinset)
  intro j hj
  exact exceptionalTerm_zero_outside S b X ψ t hw j (by simpa only [Set.Finite.mem_toFinset] using hj)

lemma exceptionalStatistic_abs_le_count {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : HuangCarrierGeometry G H}
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (ψ : ℝ → ℝ) (t F : ℝ) (ht : t<1/4)
    (hF : 0≤F) (hψ : ∀ x : ℝ, |ψ x|≤F)
    (hw : ∀ ell : ℝ, 0<ell → ell<1/4 → t<ell → ψ (exceptionalMultiplier b ell)=0) :
    |exceptionalStatistic S b X ψ|≤F*(huangPositiveCount S X t : ℝ) := by
  let hs := R.finite_below g n X t ht
  rw [exceptionalStatistic_eq_finite_sum S R b X ψ t ht hw]
  calc
    _ ≤ ∑ j∈hs.toFinset, |exceptionalTerm S b X ψ j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈hs.toFinset, F := by
      apply sum_le_sum
      intro j _
      cases he : S.positiveEigenvalue X j with
      | none => simpa [exceptionalTerm,he] using hF
      | some ell =>
        by_cases hh : 0<ell ∧ ell<1/4
        · simp only [exceptionalTerm,he,ite_eq_left hh]
          exact hψ (exceptionalMultiplier b ell)
        · simp only [exceptionalTerm,he,ite_eq_right hh,abs_zero]
          exact hF
    _ = F*(huangPositiveCount S X t : ℝ) := by
      simp only [sum_const,nsmul_eq_mul,huangPositiveCount,Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ hs]
      ring

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (W : WP.V5.Local.WPSource.ClassicalWPSource B) (S : SpectralGeometry H)
  (R : HuangSpectralRealization G H A S)

lemma smoothRemovedTrace_eq_finite_sum (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (b : HuangBump) (L : ℝ) (Q : ℕ)
    (ψ : ℝ → ℝ) (t : ℝ) (ht : t<1/4)
    (hw : ∀ ell : ℝ, 0<ell → ell<1/4 → t<ell → ψ (exceptionalMultiplier b ell)=0) :
    smoothRemovedTrace A B W S R g n hs X b L Q ψ =
      ∑ j∈(R.finite_below g n X t ht).toFinset,
        exceptionalTerm S b X ψ j*retainedMass A B W S R g n hs X L Q j := by
  apply tsum_eq_sum
  intro j hj
  rw [exceptionalTerm_zero_outside S b X ψ t hw j
    (by simpa only [Set.Finite.mem_toFinset] using hj),zero_mul]

/-- Actual unweighting inequality from finite spectral sums. The count on the
right is the full actual count, including residual multiplicities. -/
theorem actual_retained_trace_loss (g n Q : ℕ) (hg : 3≤g) (hn : 1≤n) (hQ : 1≤Q)
    (X : G.Moduli g n (fun _=>0)) (b : HuangBump) (L ε F : ℝ) (hL : 1≤L)
    (hε : 0<ε) (hεq : ε<1/4) (hF : 0≤F) (ψ : ℝ → ℝ)
    (hψ : ∀ x : ℝ, |ψ x|≤F)
    (hw : ∀ ell : ℝ, 0<ell → ell<1/4 → 1/4-ε<ell → ψ (exceptionalMultiplier b ell)=0) :
    |exceptionalStatistic S b X ψ-
      smoothRemovedTrace A B W S R g n (by unfold WP.Stable;omega) X b L Q ψ| ≤
        F*exp (-(2*sqrt ε*L)*(Q:ℝ))*(huangPositiveCount S X (1/4-ε):ℝ) := by
  have ht : 1/4-ε<(1/4:ℝ) := by linarith
  let hf := R.finite_below g n X (1/4-ε) ht
  rw [exceptionalStatistic_eq_finite_sum S R b X ψ (1/4-ε) ht hw,
    smoothRemovedTrace_eq_finite_sum A B W S R g n _ X b L Q ψ (1/4-ε) ht hw,
    ←sum_sub_distrib]
  calc
    _ ≤ ∑ j∈hf.toFinset, |exceptionalTerm S b X ψ j-
        exceptionalTerm S b X ψ j*retainedMass A B W S R g n _ X L Q j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈hf.toFinset, F*exp (-(2*sqrt ε*L)*(Q:ℝ)) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨ell,he,hel⟩ := (Set.Finite.mem_toFinset hf).mp hj
      have hp := S.positive X j ell he
      have hell : ell<1/4 := hel.trans_lt ht
      have hm := eigen_retained_mass G H A B W S R g n Q hg hn hQ X L ε ell hL hε hεq j he hel
      have hterm : exceptionalTerm S b X ψ j=ψ (exceptionalMultiplier b ell) := by
        simp only [exceptionalTerm,he,ite_eq_left (show 0<ell ∧ ell<1/4 from ⟨hp,hell⟩)]
      rw [hterm,show ψ (exceptionalMultiplier b ell)-ψ (exceptionalMultiplier b ell)*
        retainedMass A B W S R g n _ X L Q j = ψ (exceptionalMultiplier b ell)*
          (1-retainedMass A B W S R g n _ X L Q j) by ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr hm.2.1)]
      exact mul_le_mul (hψ _) hm.2.2 (sub_nonneg.mpr hm.2.1) hF
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,huangPositiveCount,Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ hf]
      ring

end WP.V5.Spectral.CriticalMeanProof
