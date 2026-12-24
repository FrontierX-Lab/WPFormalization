import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorBinomialOriginal
import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.FullRetainedMass
import Mathlib.Data.Set.Card

/-! The retained low-spectrum contribution of the literal binomial detector
at the exact physical cutoff in (J.27). -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.ActualTraceReview

open WP.External WP.V5.Local.WPSource WP.V5.Spectral
open CriticalMeanProof RetainedMassSource PhysicalEnergy
open Set Finset Polynomial MeasureTheory

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)

/-- Each actual counted eigenmode contributes at least one quarter to the
retained low spectrum at the printed degree cutoff. The multiplier and the
cusp truncation are those of the actual source surface. -/
theorem original_detector_retained_eigenmode_lower
    (g n Q : ℕ) (hs : WP.Stable g n) (hn : 1 ≤ n) (X : G.Moduli g n (fun _ => 0))
    (b : HuangBump) (L ε : ℝ) (hL : 1 ≤ L) (hε : 0 < ε) (hεq : ε < 1/4)
    (hDegree : detectorDegreeThreshold b L ε ≤ Q)
    (j : ℕ) (ell : ℝ) (he : S.positiveEigenvalue X j = some ell) (heq : ell ≤ 1/4-ε) :
    let a := huangMultiplierA b
    let θ := detectorTheta b ε
    let p := detectorPolynomial a θ Q
    1/4 ≤ exceptionalTerm S b X p.eval j *
      retainedMass A B W S R g n hs X L Q j := by
  dsimp only
  let a := huangMultiplierA b
  let θ := detectorTheta b ε
  let p := detectorPolynomial a θ Q
  have hQ : 1 ≤ Q := by
    have h2 : 2 ≤ detectorWindowDegree b ε := le_max_left _ _
    have hW : detectorWindowDegree b ε ≤ detectorDegreeThreshold b L ε := le_max_left _ _
    omega
  have he0 := S.positive X j ell he
  have he4 : ell < 1/4 := by linarith only [heq,hε]
  have heCoord : exceptionalMultiplier b ell ∈ Set.Icc (detectorBeta b ε) a := by
    have hAnti := (multiplier_strictAntiOn b).antitoneOn
    constructor
    · exact hAnti he4.le (show (1:ℝ)/4-ε ∈ Set.Iic (1/4) from Set.mem_Iic.mpr (sub_le_self _ hε.le)) heq
    · change exceptionalMultiplier b ell ≤ huangMultiplierA b
      rw [← multiplier_zero b]
      exact hAnti (by norm_num : (0:ℝ) ∈ Set.Iic (1/4)) he4.le he0.le
  obtain ⟨_,_,_,_,hFamily⟩ := actual_j12_detector_scalar_family b ε L hε hεq hL
  obtain ⟨_,_,hTail,hBumpLoss,hMassLoss⟩ := (hFamily Q hQ).2.2.2.2.2 hDegree
  have hAt : (1/2:ℝ) ≤ p.eval (exceptionalMultiplier b ell) :=
    (by linarith only [hBumpLoss] :
      (1/2:ℝ) ≤ 1-Real.exp (-8*detectorKappa b ε*(Q:ℝ))).trans (hTail _ heCoord)
  let φ := R.eigenfunction g n X j
  have hInner := R.orthonormal g n X j j ell ell he he
  simp only [ite_true] at hInner
  rw [integral_inner_self_eq_normSq] at hInner
  have hUnit : (∫ x, Complex.normSq (φ x) ∂(A.ambient.model g n X).surface.area) = 1 := by
    exact_mod_cast hInner
  have hMass := (source_retained_mass_complete A B W g n hs hn X L ε ell Q hL hQ hε
    φ (R.equation g n X j ell he) he0 heq hUnit).2.2.2
  change 1-Real.exp (-(2*Real.sqrt ε*L)*(Q:ℝ)) ≤ retainedMass A B W S R g n hs X L Q j at hMass
  have hM : (1/2:ℝ) ≤ retainedMass A B W S R g n hs X L Q j :=
    by linarith only [hMass,hMassLoss]
  simp only [exceptionalTerm,he,ite_eq_left (show 0 < ell ∧ ell < 1/4 from ⟨he0,he4⟩)]
  exact (by norm_num : (1/4:ℝ) ≤ (1/2)*(1/2)).trans
    (mul_le_mul hAt hM (by norm_num) (by linarith only [hAt]))

/-- The finite retained sum keeps the complete low-spectrum multiplicity,
including residual modes, and dominates one quarter of the actual count. -/
theorem original_detector_retained_sum_lower
    (g n Q : ℕ) (hs : WP.Stable g n) (hn : 1 ≤ n) (X : G.Moduli g n (fun _ => 0))
    (b : HuangBump) (L ε : ℝ) (hL : 1 ≤ L) (hε : 0 < ε) (hεq : ε < 1/4)
    (hDegree : detectorDegreeThreshold b L ε ≤ Q) :
    let t := (1:ℝ)/4-ε
    let s := (R.finite_below g n X t (sub_lt_self _ hε)).toFinset
    let p := detectorPolynomial (huangMultiplierA b) (detectorTheta b ε) Q
    (huangPositiveCount S X t : ℝ) ≤ 4*∑ j ∈ s,
      exceptionalTerm S b X p.eval j *
        retainedMass A B W S R g n hs X L Q j := by
  dsimp only
  let t := (1:ℝ)/4-ε
  have ht : t < 1/4 := by dsimp only [t]; linarith only [hε]
  let hf := R.finite_below g n X t ht
  let p := detectorPolynomial (huangMultiplierA b) (detectorTheta b ε) Q
  change (huangPositiveCount S X t : ℝ) ≤ 4*∑ j ∈ hf.toFinset,
    exceptionalTerm S b X p.eval j *
      retainedMass A B W S R g n hs X L Q j
  have hSum : (∑ _j ∈ hf.toFinset, (1/4:ℝ)) ≤ ∑ j ∈ hf.toFinset,
      exceptionalTerm S b X p.eval j *
        retainedMass A B W S R g n hs X L Q j := by
    apply sum_le_sum
    intro j hj
    obtain ⟨ell,he,heq⟩ := (Set.Finite.mem_toFinset hf).mp hj
    exact original_detector_retained_eigenmode_lower A B W S R g n Q hs hn X b L ε hL hε hεq
      hDegree j ell he heq
  rw [sum_const,nsmul_eq_mul] at hSum
  have hCount : huangPositiveCount S X t = hf.toFinset.card := by
    rw [huangPositiveCount,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card _ hf]
  rw [hCount]
  linarith only [hSum]

end WP.V5.Spectral.ActualTraceReview
