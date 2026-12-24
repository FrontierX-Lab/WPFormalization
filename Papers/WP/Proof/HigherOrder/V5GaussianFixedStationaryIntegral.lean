import Papers.WP.Proof.HigherOrder.V5GaussianFixedAmplitudeJets

set_option maxHeartbeats 6000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_odd_functional_of_tilt_reflection (F : ℝ → ℂ → ℂ) (Q : ℕ → Polynomial ℝ)
    (hcoeff : ∀ n w, WP.coeff (F w) n=Polynomial.eval₂ Complex.ofRealHom (Complex.I*(w:ℂ)) (Q n))
    (hpar : ∀ w : ℝ, F (-w)=(fun τ : ℂ => F w (τ*(-1))))
    (n : ℕ) (hn : Odd n) : gaussianFunctional (Q n)=0 := by
  have hc (w : ℝ) : WP.coeff (F (-w)) n= -WP.coeff (F w) n := by
    rw [hpar,coeff_complex_scale_right,hn.neg_one_pow]
    ring
  let f : ℝ → ℂ := fun w => Real.exp (-(1/2:ℝ)*w^2) • WP.coeff (F w) n
  have ho (w : ℝ) : f (-w)= -f w := by dsimp [f]; rw [neg_sq,hc,mul_neg]
  have he : (∫ w : ℝ,f (-w))=∫ w : ℝ,f w := integral_neg_eq_self f volume
  simp_rw [ho] at he
  rw [integral_neg] at he
  have hz : (∫ w : ℝ,f w)=0 := by linear_combination -(1/2:ℂ)*he
  have hi := (gaussian_coeff_integral_of_imaginary_polynomial F (Q n) n (hcoeff n)).2
  change (∫ w : ℝ,f w)=(Real.sqrt (2*Real.pi):ℂ)*(gaussianFunctional (Q n):ℂ) at hi
  have hroot : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (show 0 < 2*Real.pi by positivity)).ne'
  rw [hi] at hz
  exact_mod_cast (mul_eq_zero.mp hz).resolve_left hroot

lemma gaussian_fixed_stationary_integral_expansion (P : PsiTheory) (p s : ℕ) (x : ℝ)
    (S B β Γ : ℂ → ℂ)
    (hS : AnalyticAt ℂ S (x:ℂ)) (hB : AnalyticAt ℂ B (x:ℂ))
    (hSr : (fun t : ℝ => S (t:ℂ))=ᶠ[𝓝 x] (fun t : ℝ => (extractionS t:ℂ)))
    (hBr : (fun t : ℝ => B (t:ℂ))=ᶠ[𝓝 x] (fun t : ℝ => (Real.log (extractionB p t):ℂ)))
    (hvar : 0 < euler Psi x) (hβ : AnalyticAt ℂ β 0) (hβ0 : β 0=0)
    (hfac : centeredExponentialSlice S (x:ℂ) (Complex.I/(Real.sqrt (euler Psi x):ℂ))=ᶠ[𝓝 0]
      (fun u : ℂ => u^2*(β u-(1/2:ℂ))))
    (hΓ : AnalyticAt ℂ Γ (x:ℂ))
    (hΓr : (fun t : ℝ => Γ (t:ℂ))=ᶠ[𝓝 x]
      (fun t : ℝ => (markedCoefficient P p s (inverseY t):ℂ))) (R0 : ℝ) (hR0 : 0 < R0) :
    ∃ (A : ℂ × ℂ → ℂ) (R : ℝ), 0 < R ∧ R ≤ R0 ∧
      (∀ τ u : ℂ,A (τ,u)=extractionPremorseGermAmplitude B (fun _ => Γ) x 0 u) ∧
      ∀ K : ℕ, ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ h : ℝ, H ≤ h →
        ‖rawScaledGaussianIntegral β A R h-(Real.sqrt (2*Real.pi):ℂ)*
          ∑ m ∈ Finset.range (K+1),(fixedAmplitudeCG2Coefficient P p s m x:ℂ)/(h:ℂ)^m‖ ≤
          C/h^(K+1) := by
  let c : ℂ := Complex.I/(Real.sqrt (euler Psi x):ℂ)
  let A : ℂ × ℂ → ℂ := fun v => Complex.exp (B ((x:ℂ)*Complex.exp (c*v.2))-B (x:ℂ))*
    Γ ((x:ℂ)*Complex.exp (c*v.2))
  have harg : AnalyticAt ℂ (fun v : ℂ × ℂ => (x:ℂ)*Complex.exp (c*v.2)) (0,0) :=
    analyticAt_const.mul ((analyticAt_const.mul analyticAt_snd).cexp)
  have harg0 : (x:ℂ)*Complex.exp (c*((0,0):ℂ × ℂ).2)=(x:ℂ) := by simp
  have hAj : AnalyticAt ℂ A (0,0) :=
    (((hB.comp_of_eq harg harg0).sub analyticAt_const).cexp).mul (hΓ.comp_of_eq harg harg0)
  obtain ⟨R,M,hR,hRR0,hM,hstate,hFa,hbound⟩ := stationary_joint_cauchy_family_below β A R0 hR0 hβ hAj hβ0
  let F : ℝ → ℂ → ℂ := fun w τ => Complex.exp ((w:ℂ)^2*β (τ*(w:ℂ)))*A (τ,τ*(w:ℂ))
  let Q : ℕ → Polynomial ℝ := gaussianFixedAmplitudeNumeratorPolynomial P p s x
  have hcoeff (n : ℕ) (w : ℝ) : WP.coeff (F w) n=
      Polynomial.eval₂ Complex.ofRealHom (Complex.I*(w:ℂ)) (Q n) := by
    have he : F w=(fun τ : ℂ => Complex.exp ((w:ℂ)^2*β (τ*(w:ℂ))+
        (B ((x:ℂ)*Complex.exp ((Complex.I*(w:ℂ)/(Real.sqrt (euler Psi x):ℂ))*τ))-B (x:ℂ)))*
        Γ ((x:ℂ)*Complex.exp ((Complex.I*(w:ℂ)/(Real.sqrt (euler Psi x):ℂ))*τ))) := by
      funext τ
      dsimp [F,A,c]
      rw [show (Complex.I/(Real.sqrt (euler Psi x):ℂ))*(τ*(w:ℂ))=
        (Complex.I*(w:ℂ)/(Real.sqrt (euler Psi x):ℂ))*τ by ring,Complex.exp_add]
      ring
    rw [he]
    exact gaussian_fixed_amplitude_actual_tilt_jets P p s x (w:ℂ) S B β Γ hS hB hSr hBr hvar hβ hβ0 hfac hΓ hΓr n
  have hpar (w : ℝ) : F (-w)=(fun τ : ℂ => F w (τ*(-1))) := by
    funext τ
    dsimp [F,A]
    simp only [Complex.ofReal_neg,neg_sq,mul_neg,neg_mul,mul_one]
  have hodd (n : ℕ) (hn : Odd n) : gaussianFunctional (Q n)=0 :=
    gaussian_odd_functional_of_tilt_reflection F Q hcoeff hpar n hn
  have hpoly (τ : ℂ) (K : ℕ) :
      (∑ n ∈ Finset.range (2*(K+1)),τ^n*
        (∫ w : ℝ,Real.exp (-(1/2:ℝ)*w^2) • (Polynomial.map Complex.ofRealHom (Q n)).eval (Complex.I*(w:ℂ))))=
      (Real.sqrt (2*Real.pi):ℂ)*∑ m ∈ Finset.range (K+1),
        (fixedAmplitudeCG2Coefficient P p s m x:ℂ)*(τ^2)^m := by
    have hMoment (n : ℕ) : (∫ w : ℝ,Real.exp (-(1/2:ℝ)*w^2) •
        (Polynomial.map Complex.ofRealHom (Q n)).eval (Complex.I*(w:ℂ)))=
        (Real.sqrt (2*Real.pi):ℂ)*(gaussianFunctional (Q n):ℂ) := gaussianFunctional_integral_realization (Q n)
    simp_rw [hMoment]
    rw [gaussian_sum_range_pairs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _hm
    rw [hodd (2*m+1) (by exact ⟨m,by omega⟩)]
    simp only [Complex.ofReal_zero,mul_zero,add_zero,pow_mul]
    change (τ^2)^m*((Real.sqrt (2*Real.pi):ℂ)*(fixedAmplitudeCG2Coefficient P p s m x:ℂ))= _
    ring
  refine ⟨A,R,hR,hRR0,(fun _τ _u => rfl),?_⟩
  intro K
  obtain ⟨C,hC,herror⟩ := stationary_polynomial_integral_expansion F Q M R hM.le hR hFa hbound
    (2*(K+1)) (fun n _hn w => hcoeff n w)
  obtain ⟨H,hH,hsmall⟩ := inverse_sqrt_stationary_threshold R hR
  refine ⟨C,H,hC,hH,?_⟩
  intro h hhH
  have hh : 0 < h := hH.trans_le hhH
  obtain ⟨hτ,hτsmall⟩ := hsmall h hhH
  have hi := stationary_joint_local_integrable β A R (1/Real.sqrt h) hR hτ
    (hτsmall.trans (min_le_right _ _)) (fun u v hu hv => ⟨(hstate u v hu hv).1,(hstate u v hu hv).2.1⟩)
  have he := herror (1/Real.sqrt h) hτ hτsmall hi
  rw [hpoly,(inverse_sqrt_even_power h hh (K+1)).2] at he
  have hp : (∑ m ∈ Finset.range (K+1),(fixedAmplitudeCG2Coefficient P p s m x:ℂ)*
      ((((1/Real.sqrt h:ℝ):ℂ))^2)^m)=
      ∑ m ∈ Finset.range (K+1),(fixedAmplitudeCG2Coefficient P p s m x:ℂ)/(h:ℂ)^m := by
    apply Finset.sum_congr rfl
    intro m _hm
    rw [←pow_mul,(inverse_sqrt_even_power h hh m).1]
    ring
  rw [hp] at he
  exact he.trans_eq (by ring)

end WP.HigherOrder.V5
