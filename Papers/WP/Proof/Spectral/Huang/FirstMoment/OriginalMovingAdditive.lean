import Papers.WP.Proof.Spectral.Huang.FirstMoment.SharpActualFirstMoment
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SourceProbability
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete

/-! The original §16 additive thresholds on the same Huang truncation,
without reducing to a sequence with a fixed critical cusp ratio. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace WP.V5.Spectral.NormalSourceMean
open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof DetectorProof SharpFirstMoment Real MeasureTheory Polynomial
open scoped _root_.Topology
universe u v w

private theorem moving_cast_pow_le {a b m k : ℕ} (hab : a ≤ b) (hm : m ≤ k) (hb : 1 ≤ b) :
    (a : ℝ)^m ≤ (b : ℝ)^k :=
  (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hab) _).trans
    (pow_le_pow_right₀ (by exact_mod_cast hb) hm)

private theorem moving_huang_order_le {L : ℝ} {Q j : ℕ}
    (hQ : 1 ≤ Q) (hj : j ≤ Q) :
    huangOrder Q ((j : ℝ)*L) ≤ (⌈L⌉₊+2)*Q := by
  have hJL : ⌈(j : ℝ)*L⌉₊ ≤ j*⌈L⌉₊ := Nat.ceil_le.mpr (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil L) (Nat.cast_nonneg _))
  have hJQ := hJL.trans (Nat.mul_le_mul_right ⌈L⌉₊ hj)
  unfold huangOrder
  rw [Nat.add_mul,mul_comm ⌈L⌉₊]
  omega

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered)
  (b : HuangBump) (d : HuangPolynomialData G H A b)

/-- The actual base error and first moment at the prescribed additive threshold. -/
def MovingFirstMomentAt (c₃ : ℕ) (I bf : ℝ) : Prop :=
  ∀ (g n : ℕ), 1 ≤ n →
    (c₃ : ℝ)*(n+1:ℝ)^2 + ((2*c₃:ℕ):ℝ)^c₃*(n+1:ℝ) ≤ (g:ℝ) →
    ∃ hg : 3 ≤ g,
      |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) d.length -
        huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g:ℝ) ∧
      ∀ Q : ℕ, 1 ≤ Q →
        (Integrable (fun X => actualTrace A B W g n (by unfold Stable; omega) X b Q 1 d.length)
          (wpProbability G g n) ∧
          (∫ X, actualTrace A B W g n (by unfold Stable; omega) X b Q 1 d.length
            ∂wpProbability G g n) ≤ firstMomentConstant b I bf*((g:ℝ)+(n:ℝ)*Q)) ∧
        ∀ p : Polynomial ℝ, (Polynomial.X*p).natDegree ≤ Q →
          Integrable (fun X => actualTrace A B W g n (by unfold Stable; omega) X b Q p d.length)
            (wpProbability G g n) ∧
          Integrable (fun X => huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p))
            ((Q:ℝ)*d.length)) (wpProbability G g n)

include D in
/-- The actual original additive-domain base error, with a simultaneous
first moment and polynomial trace integrability at every degree Q. -/
theorem original_moving_additive_first_moment :
    ∃ (c₃ : ℕ) (I bf : ℝ), 2 ≤ c₃ ∧ 0 ≤ I ∧ 0 ≤ bf ∧
      MovingFirstMomentAt G H A B W b d c₃ I bf := by
  obtain ⟨C,hC,hExpansion⟩ := WP.V5.Spectral.Classical.actual_source_orbital_expansion G H A B W D
  obtain ⟨I, _, _, hI, _, _, hscalar⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩
  obtain ⟨bf, hbf, hpar⟩ := base_parabolic_linear b d.length d.length_ge_one
    ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩
  let o := huangOrder 0 d.length
  let F := ((C*o:ℕ):ℝ)^(C*o)*Real.exp (3*d.length)*d.bound
  obtain ⟨M,hM⟩ := exists_nat_ge F
  let c₃ := max 2 (max C (max (C*o) M))
  have hc₃ : 2 ≤ c₃ := le_max_left _ _
  have hCc : C ≤ c₃ := (le_max_left _ _).trans (le_max_right _ _)
  have hOc : C*o ≤ c₃ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hFc : F ≤ (c₃ : ℝ) := hM.trans (by
    exact_mod_cast (show M ≤ c₃ from (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  refine ⟨c₃,I,bf,hc₃,hI,hbf,?_⟩
  intro g n hn hDomain
  let s := (n+1:ℝ)
  have hs : 2 ≤ s := by
    dsimp only [s]
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hcR : (2:ℝ) ≤ c₃ := by exact_mod_cast hc₃
  have hGen : (c₃:ℝ)*s^2 ≤ g := le_trans
    (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith))) hDomain
  have hTwo : 2*s^2 ≤ (g:ℝ) := (mul_le_mul_of_nonneg_right hcR (sq_nonneg s)).trans hGen
  have hSquare : s ≤ s^2 := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ s by linarith) (show 0 ≤ s by linarith)
    simpa only [mul_one,pow_two] using h
  have hg3 : 3 ≤ g := by
    have h : (3:ℝ) ≤ g := by linarith only [hTwo,hSquare,hs]
    exact_mod_cast h
  have hgPos : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hng : n ≤ g := by
    have h : (n:ℝ) ≤ g := by
      have hS : (n:ℝ) = s-1 := by dsimp only [s]; ring
      rw [hS]
      linarith only [hTwo,hSquare,hs]
    exact_mod_cast h
  have hPow : ((C*o:ℕ):ℝ)^C ≤ ((2*c₃:ℕ):ℝ)^c₃ :=
    moving_cast_pow_le (hOc.trans (by omega)) hCc (by omega)
  have hAdmissible : (C:ℝ)*s^2 + ((C*o:ℕ):ℝ)^C*s ≤ g :=
    (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hCc) (sq_nonneg s))
      (mul_le_mul_of_nonneg_right hPow (by linarith))).trans hDomain
  have hf := d.convolution_tests 1 le_rfl
  simp only [Nat.cast_one,one_mul] at hf
  have hRaw := hExpansion g n 0 (huangConvolutionTest b 1) d.length d.bound hg3 hf hAdmissible
  simp only [huangOrbitalRemainder,Finset.Icc_eq_empty (by decide : ¬ 1 ≤ (0:ℕ)),
    Finset.sum_empty,sub_zero,Nat.zero_add,pow_one] at hRaw
  have hOrbital : |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) d.length -
        huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g:ℝ) := by
    refine hRaw.trans ?_
    change ((C*o:ℕ):ℝ)^(C*o)/(g:ℝ)*s^2*Real.exp (3*d.length)*d.bound ≤ (g:ℝ)
    rw [show ((C*o:ℕ):ℝ)^(C*o)/(g:ℝ)*s^2*Real.exp (3*d.length)*d.bound = F*s^2/(g:ℝ) by
      dsimp only [F]; ring]
    have hOne : F*s^2/(g:ℝ) ≤ 1 := (div_le_iff₀ hgPos).mpr
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hFc (sq_nonneg s)).trans hGen)
    exact hOne.trans (by exact_mod_cast (show 1 ≤ g by omega))
  refine ⟨hg3,hOrbital,?_⟩
  intro Q hQ
  let := positive_cusps_probability G g n (by unfold Stable; omega) hn
  have hdeg : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hid : |identityTerm b 1| ≤ I := by
    simpa only [CriticalMeanProof.realPolynomialNorm_one, mul_one] using (hscalar Q 1 hQ hdeg).1
  refine ⟨sharp_first_moment G H A B W b d I bf hI hbf hid hpar g n Q hg3 hn hng hQ hOrbital, ?_⟩
  intro p hp
  have hTest := polynomial_test_admissible b d.length d.bound (zero_le_one.trans d.length_ge_one)
    d.bound_nonneg d.convolution_tests (Polynomial.X * p) Q hp
  exact ⟨(CriticalMeanProof.full_trace_integrable_expectation G H A B W b d
    g n Q hg3 hn hQ p hp).1,
    A.orbital_integrable g n hg3 _ _ _ hTest⟩

/-- The actual original orbital estimate and the first moment with the
same `c₃`, on the same cutoff and canonical coefficients. -/
def MovingAdditiveOrbital : Prop :=
  ∃ (c₃ : ℕ) (Cadd I bf : ℝ), 2 ≤ c₃ ∧ 2 ≤ Cadd ∧ 0 ≤ I ∧ 0 ≤ bf ∧
    MovingFirstMomentAt G H A B W b d c₃ I bf ∧
    ∀ (g n Q : ℕ), 1 ≤ n → 1 ≤ Q →
      let s := (n+1:ℝ)
      let D₃ := max d.degreeExponent (3*c₃)
      let A_Q := ((3*d.coefficientBase*Q:ℕ):ℝ)^d.degreeExponent
      Cadd*s^2+Cadd*(Q:ℝ)^D₃*s ≤ (g:ℝ) →
      (c₃:ℝ)*s^2+((2*c₃:ℕ):ℝ)^c₃*s ≤ (g:ℝ) ∧
      ∃ hg : 3 ≤ g,
        (∫ X, actualTrace A B W g n (by unfold Stable; omega) X b Q 1 d.length
            ∂wpProbability G g n) ≤ firstMomentConstant b I bf*((g:ℝ)+(n:ℝ)*Q) ∧
        ∀ p : Polynomial ℝ, (Polynomial.X*p).natDegree ≤ Q →
          Integrable (fun X => actualTrace A B W g n (by unfold Stable; omega) X b Q p d.length)
            (wpProbability G g n) ∧
          huangPolynomialRemainder G H A b g n Q p d.length ≤
            (2*s^3*A_Q^3/(g:ℝ)^2 + s^2/(g:ℝ)/(2:ℝ)^Q) * huangPolynomialNorm b p

include D in
/-- The original additive polynomial orbital estimate, including the
sharp `2s³ A_Q³/g²` term and the separate `s² 2⁻Q/g` remainder. -/
theorem original_moving_additive_orbital : MovingAdditiveOrbital G H A B W b d := by
  obtain ⟨C,hC,hExpansion⟩ := WP.V5.Spectral.Classical.actual_source_orbital_expansion G H A B W D
  obtain ⟨c,I,bf,hc,hI,hbf,hFirst⟩ := original_moving_additive_first_moment G H A B W D b d
  let c₃ := max c (C*(⌈d.length⌉₊+2))
  have hc₃ : 2 ≤ c₃ := hc.trans (le_max_left _ _)
  have hCc : C ≤ c₃ := by
    have h := Nat.mul_le_mul_left C (show 1 ≤ ⌈d.length⌉₊+2 by omega)
    exact (by simpa only [mul_one] using h : C ≤ C*(⌈d.length⌉₊+2)).trans (le_max_right _ _)
  let F := (c₃:ℝ)^c₃ * exp (3*d.length) * max 1 d.bound
  let coefficientConstant := (3*d.coefficientBase:ℝ)^d.degreeExponent
  let Cadd := max 2 (max (c₃:ℝ) (max (((2*c₃:ℕ):ℝ)^c₃) (max (2*coefficientConstant) (14*F))))
  have hCadd : 2 ≤ Cadd := le_max_left _ _
  have h1 : (c₃:ℝ) ≤ Cadd := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : ((2*c₃:ℕ):ℝ)^c₃ ≤ Cadd :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA : 2*coefficientConstant ≤ Cadd :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hF : 14*F ≤ Cadd :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hFirstAt : MovingFirstMomentAt G H A B W b d c₃ I bf := by
    intro g n hn hGen
    have hcc : c ≤ c₃ := le_max_left _ _
    have hPow : ((2*c:ℕ):ℝ)^c ≤ ((2*c₃:ℕ):ℝ)^c₃ :=
      moving_cast_pow_le (Nat.mul_le_mul_left 2 hcc) hcc (by omega)
    exact hFirst g n hn ((add_le_add
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hPow (by positivity))).trans hGen)
  refine ⟨c₃,Cadd,I,bf,hc₃,hCadd,hI,hbf,hFirstAt,?_⟩
  intro g n Q hn hQ
  dsimp only
  intro hGen
  let s := (n+1:ℝ)
  let D₃ := max d.degreeExponent (3*c₃)
  let A_Q := ((3*d.coefficientBase*Q:ℕ):ℝ)^d.degreeExponent
  let monomialFactor := ((c₃*Q:ℕ):ℝ)^c₃
  let Y := exp (3*d.length)
  let Z := max 1 d.bound
  let V := monomialFactor*Y*Z
  have hs : 0 < s := by dsimp only [s]; positivity
  have hQr : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hExpo : c₃ ≤ D₃ := (by omega : c₃ ≤ 3*c₃).trans (le_max_right _ _)
  have hPowQ : 1 ≤ (Q:ℝ)^D₃ := one_le_pow₀ hQr
  have hCsub : (c:ℝ) ≤ c₃ := by exact_mod_cast (le_max_left c (C*(⌈d.length⌉₊+2)))
  have hPrior₃ : (c₃:ℝ)*s^2+((2*c₃:ℕ):ℝ)^c₃*s ≤ (g:ℝ) := by
    apply (add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg s)) ?_).trans hGen
    apply mul_le_mul_of_nonneg_right _ hs.le
    exact h2.trans (le_mul_of_one_le_right (by linarith : 0 ≤ Cadd) hPowQ)
  have hMonotone : ((2*c:ℕ):ℝ)^c ≤ ((2*c₃:ℕ):ℝ)^c₃ :=
    moving_cast_pow_le (Nat.mul_le_mul_left _ (le_max_left _ _)) (le_max_left _ _) (by omega)
  have hPrior : (c:ℝ)*s^2+((2*c:ℕ):ℝ)^c*s ≤ (g:ℝ) :=
    (add_le_add (mul_le_mul_of_nonneg_right hCsub (sq_nonneg s))
      (mul_le_mul_of_nonneg_right hMonotone hs.le)).trans hPrior₃
  obtain ⟨hg,_,hFirst⟩ := hFirst g n hn hPrior
  obtain ⟨hBase,hInt⟩ := hFirst Q hQ
  refine ⟨hPrior₃,hg,hBase.2,?_⟩
  intro p hp
  refine ⟨(hInt p hp).1,?_⟩
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hGroom : Cadd*(Q:ℝ)^D₃*s ≤ (g:ℝ) :=
    (le_add_of_nonneg_left (mul_nonneg (by linarith : 0 ≤ Cadd) (sq_nonneg s))).trans hGen
  have hAQ : A_Q = coefficientConstant*(Q:ℝ)^d.degreeExponent := by
    dsimp only [A_Q,coefficientConstant]
    push_cast
    rw [mul_pow]
  have hTailRatio : s*A_Q/(g:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hg0).mpr
    have hp : 2*A_Q ≤ Cadd*(Q:ℝ)^D₃ := by
      rw [hAQ,←mul_assoc]
      exact mul_le_mul hA (pow_le_pow_right₀ hQr (le_max_left _ _)) (by positivity) (by linarith)
    have h := (mul_le_mul_of_nonneg_right hp hs.le).trans hGroom
    linarith only [h]
  have hV : 14*V ≤ Cadd*(Q:ℝ)^D₃ := by
    calc
      14*V = (14*F)*(Q:ℝ)^c₃ := by
        simp only [V,monomialFactor,Y,Z,F,Nat.cast_mul,mul_pow]
        ring
      _ ≤ _ := mul_le_mul hF (pow_le_pow_right₀ hQr hExpo) (by positivity) (by linarith)
  have hV0 : 0 ≤ V := by dsimp only [V,monomialFactor,Y,Z]; positivity
  have hSmall : V*s/(g:ℝ) ≤ 1/14 := by
    apply (div_le_iff₀ hg0).mpr
    have h := (mul_le_mul_of_nonneg_right hV hs.le).trans hGroom
    linarith only [h]
  let Err := s^2/(g:ℝ)^2*(1/14:ℝ)^Q
  have hErr : 0 ≤ Err := by dsimp only [Err]; positivity
  have hTest (j : ℕ) (hj : 1 ≤ j) (hjQ : j ≤ Q) :
      huangOrbitalRemainder G H (huangCanonicalCoefficients G H A) g n Q
        (huangConvolutionTest b j) ((j:ℝ)*d.length) ≤ (g:ℝ)*Err := by
    let o := huangOrder Q ((j:ℝ)*d.length)
    have hO : C*o ≤ c₃*Q := by
      calc
        C*o ≤ C*((⌈d.length⌉₊+2)*Q) := Nat.mul_le_mul_left C (moving_huang_order_le hQ hjQ)
        _ = (C*(⌈d.length⌉₊+2))*Q := (Nat.mul_assoc ..).symm
        _ ≤ _ := Nat.mul_le_mul_right Q (le_max_right _ _)
    have hPositive : 1 ≤ c₃*Q := Nat.mul_pos (by omega) (by omega)
    have hPow : ((C*o:ℕ):ℝ)^C ≤ monomialFactor := moving_cast_pow_le hO hCc hPositive
    have hY : 1 ≤ Y := Real.one_le_exp (by linarith [d.length_ge_one])
    have hZ : 1 ≤ Z := le_max_left _ _
    have hX : 0 ≤ monomialFactor := by dsimp only [monomialFactor]; positivity
    have hXV : monomialFactor ≤ V := by
      exact (le_mul_of_one_le_right hX hY).trans (le_mul_of_one_le_right (by positivity) hZ)
    have hAdmissible : (C:ℝ)*s^2 + ((C*o:ℕ):ℝ)^C*s ≤ (g:ℝ) := by
      apply (add_le_add ?_ ?_).trans hGen
      · exact mul_le_mul_of_nonneg_right ((by exact_mod_cast hCc : (C:ℝ) ≤ c₃).trans h1) (sq_nonneg s)
      · apply mul_le_mul_of_nonneg_right _ hs.le
        exact hPow.trans (hXV.trans ((le_mul_of_one_le_left hV0 (by norm_num : (1:ℝ)≤14)).trans hV))
    have hRaw := hExpansion g n Q (huangConvolutionTest b j) ((j:ℝ)*d.length) d.bound
      hg (d.convolution_tests j hj) hAdmissible
    have hPoly : ((C*o:ℕ):ℝ)^(C*o) ≤ monomialFactor^Q := by
      dsimp only [monomialFactor]
      rw [←pow_mul]
      exact moving_cast_pow_le hO hO hPositive
    have hExp : exp (3*((j:ℝ)*d.length)) ≤ Y^Q := by
      dsimp only [Y]
      rw [←Real.exp_nat_mul]
      apply exp_le_exp.mpr
      have hJ : (j:ℝ) ≤ Q := by exact_mod_cast hjQ
      nlinarith [mul_nonneg (sub_nonneg.mpr hJ) (show 0 ≤ d.length by linarith [d.length_ge_one])]
    have hBound : d.bound ≤ Z^Q := (le_max_right _ _).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hZ hQ)
    have hProduct : ((C*o:ℕ):ℝ)^(C*o)*exp (3*((j:ℝ)*d.length))*d.bound ≤ V^Q := by
      dsimp only [V]
      rw [mul_pow,mul_pow]
      exact mul_le_mul (mul_le_mul hPoly hExp (Real.exp_pos _).le (pow_nonneg hX _)) hBound
        d.bound_nonneg (by positivity)
    refine hRaw.trans ?_
    change ((C*o:ℕ):ℝ)^(C*o)/(g:ℝ)^(Q+1)*s^(Q+2)*exp (3*((j:ℝ)*d.length))*d.bound ≤ _
    calc
      _ = (((C*o:ℕ):ℝ)^(C*o)*exp (3*((j:ℝ)*d.length))*d.bound)*(s^(Q+2)/(g:ℝ)^(Q+1)) := by ring
      _ ≤ V^Q*(s^(Q+2)/(g:ℝ)^(Q+1)) := mul_le_mul_of_nonneg_right hProduct (by positivity)
      _ = (g:ℝ)*(s^2/(g:ℝ)^2)*(V*s/(g:ℝ))^Q := by
        rw [pow_succ (g:ℝ) Q,pow_add s Q 2,div_pow,mul_pow]
        field_simp [hg0.ne']
        simp only [V,mul_pow]
        ring
      _ ≤ (g:ℝ)*Err := by
        dsimp only [Err]
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hSmall _) (by positivity)
  have hNorm := huangPolynomialBound_norm b p (by linarith [d.multiplier_gt_one])
  have h := d.transfer g n Q p (huangPolynomialNorm b p) Err hg hn hQ hp hNorm hErr hTailRatio hTest
  refine h.trans_eq ?_
  change (2*s^3*A_Q^3/(g:ℝ)^2+7^Q*(g:ℝ)*Err) * huangPolynomialNorm b p = _
  have hRem : 7^Q*(g:ℝ)*Err = s^2/(g:ℝ)/(2:ℝ)^Q := by
    dsimp only [Err]
    rw [show (7:ℝ)^Q*(g:ℝ)*(s^2/(g:ℝ)^2*(1/14:ℝ)^Q) =
      (s^2/(g:ℝ))*((7:ℝ)^Q*(1/14:ℝ)^Q) by field_simp [hg0.ne']]
    rw [←mul_pow]
    norm_num [div_pow]
    exact (div_eq_mul_inv _ _).symm
  rw [hRem]

include D in
/-- Both additive estimates on the canonical source, with the transfer
record supplied by the proved actual-source construction. -/
theorem original_moving_additive_of_actual_source :
    ∃ d : HuangPolynomialData G H A b, MovingAdditiveOrbital G H A B W b d := by
  obtain ⟨d⟩ := ActualSourcePolynomial.actual_source_polynomial_data G H A B W D b
  exact ⟨d, original_moving_additive_orbital G H A B W D b d⟩

end WP.V5.Spectral.NormalSourceMean
