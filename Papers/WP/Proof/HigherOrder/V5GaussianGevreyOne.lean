import Papers.WP.Proof.HigherOrder.V5ExtractionOrderControl
import Papers.WP.Proof.Analysis.GaussianModelRemainder

/-! Gaussian extraction of actual analytic Gevrey-one amplitude families.
The integrals and coefficients are the existing gaussianAmplitudeIntegral,
gaussianPolynomialAmplitude and gaussianModelCoefficient; none is redefined. -/
noncomputable section
open MeasureTheory Set
namespace WP.Analysis.V5
lemma gaussian_gevrey_one_taylor_family (f:ℕ→ℂ→ℂ) (C B R r h:ℝ)
    (hC:0≤C) (hB:0≤B) (hR:0<R) (hr:0<r) (hrR:r≤R/2) (hh:0<h)
    (hf:∀s,DifferentiableOn ℂ (f s) (Metric.closedBall 0 R))
    (hbound:∀s z,z∈Metric.sphere (0:ℂ) R→‖f s z‖≤C*B^s*(s.factorial:ℝ)) (K:ℕ) :
    ‖∑s∈Finset.range (K+1),(Real.sqrt h:ℂ)/(h:ℂ)^s*
      (∫x:ℝ in Icc (-r) r,Real.exp (-(h/2)*x^2) •
        (f s (x:ℂ)-∑m∈Finset.range (2*(K+1-s)),WP.coeff (f s) m*(x:ℂ)^m))‖≤
      (2*C*Real.sqrt (4*Real.pi))*(2*max B (4/R^2))^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by
  let A:ℝ := 2*C*Real.sqrt (4*Real.pi)
  let D:ℝ := 4/R^2
  let e:ℕ→ℝ := fun s=>B^s*(s.factorial:ℝ)*D^(K+1-s)*((K+1-s).factorial:ℝ)
  have hA:0≤A := by dsimp [A];positivity
  have hD:0≤D := by dsimp [D];positivity
  have hterm (s:ℕ) (hs:s∈Finset.range (K+1)) :
      ‖(Real.sqrt h:ℂ)/(h:ℂ)^s*
        (∫x:ℝ in Icc (-r) r,Real.exp (-(h/2)*x^2) •
          (f s (x:ℂ)-∑m∈Finset.range (2*(K+1-s)),WP.coeff (f s) m*(x:ℂ)^m))‖≤
        A/h^(K+1)*e s := by
    let I:ℂ := ∫x:ℝ in Icc (-r) r,Real.exp (-(h/2)*x^2) •
      (f s (x:ℂ)-∑m∈Finset.range (2*(K+1-s)),WP.coeff (f s) m*(x:ℂ)^m)
    have hM:0≤C*B^s*(s.factorial:ℝ) := by positivity
    have hb:=gaussian_local_taylor_remainder_normalized (f s) R (C*B^s*(s.factorial:ℝ)) r h
      hR hM hr hrR hh (hf s) (hbound s) (K+1-s)
    change Real.sqrt h*‖I‖≤_ at hb
    have hn : ‖(Real.sqrt h:ℂ)/(h:ℂ)^s*I‖=(Real.sqrt h*‖I‖)/h^s := by
      simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hh,abs_of_nonneg (Real.sqrt_nonneg h)]
      ring
    change ‖(Real.sqrt h:ℂ)/(h:ℂ)^s*I‖≤_
    rw [hn]
    apply (div_le_div_of_nonneg_right hb (pow_nonneg hh.le s)).trans_eq
    have hplus:s+(K+1-s)=K+1 := Nat.add_sub_of_le (Finset.mem_range.mp hs).le
    have hp:h^s*h^(K+1-s)=h^(K+1) := by rw [←pow_add,hplus]
    dsimp only [A,e,D]
    rw [div_div,←hp]
    field_simp
  calc _ ≤ ∑s∈Finset.range (K+1),‖(Real.sqrt h:ℂ)/(h:ℂ)^s*
          (∫x:ℝ in Icc (-r) r,Real.exp (-(h/2)*x^2) •
            (f s (x:ℂ)-∑m∈Finset.range (2*(K+1-s)),WP.coeff (f s) m*(x:ℂ)^m))‖ := norm_sum_le _ _
       _ ≤ ∑s∈Finset.range (K+1),A/h^(K+1)*e s := Finset.sum_le_sum hterm
       _ = A/h^(K+1)*(∑s∈Finset.range (K+1),e s) := (Finset.mul_sum _ _ _).symm
       _ ≤ A/h^(K+1)*((2*max B D)^(K+1)*((K+1).factorial:ℝ)) :=
            mul_le_mul_of_nonneg_left (gaussian_gevrey_one_convolution B D hB hD K) (by positivity)
       _ = _ := by dsimp only [A,D];ring

lemma gaussian_gevrey_one_polynomial_tail_family (f:ℕ→ℂ→ℂ) (C B R r h:ℝ)
    (hC:0≤C) (hB:0≤B) (hR:0<R) (hr:0<r) (hh:0<h)
    (hf:∀s,DifferentiableOn ℂ (f s) (Metric.closedBall 0 R))
    (hbound:∀s z,z∈Metric.sphere (0:ℂ) R→‖f s z‖≤C*B^s*(s.factorial:ℝ))
    (K:ℕ) (hwindow:B*((K:ℝ)+1)/h≤1/2) (hsmall:8*((K:ℝ)+1)≤h) :
    ‖∑s∈Finset.range (K+1),(Real.sqrt h:ℂ)/(h:ℂ)^s*
      (∫x:ℝ in (Icc (-r) r)ᶜ,Real.exp (-(h/2)*x^2) •
        (∑m∈Finset.range (2*(K+1-s)),WP.coeff (f s) m*(x:ℂ)^m))‖≤
      4*C*Real.sqrt (8*Real.pi)*(2*max 1 R⁻¹)^(2*(K+1))*Real.exp (-(h/4)*r^2) := by
  let D:ℝ := 2*max 1 R⁻¹
  let A:ℝ := 2*C*D^(2*(K+1))*Real.exp (-(h/4)*r^2)*Real.sqrt (8*Real.pi)
  let e:ℕ→ℝ := fun s=>B^s*(s.factorial:ℝ)/h^s
  have hD:1≤D := by dsimp [D];linarith [le_max_left (1:ℝ) R⁻¹]
  have hA:0≤A := by dsimp [A];positivity
  have hterm (s:ℕ) (hs:s∈Finset.range (K+1)) :
      ‖(Real.sqrt h:ℂ)/(h:ℂ)^s*
        (∫x:ℝ in (Icc (-r) r)ᶜ,Real.exp (-(h/2)*x^2) •
          (∑m∈Finset.range (2*(K+1-s)),WP.coeff (f s) m*(x:ℂ)^m))‖≤A*e s := by
    let M:ℝ := C*B^s*(s.factorial:ℝ)
    let N:ℕ := K+1-s
    let I:ℂ := ∫x:ℝ in (Icc (-r) r)ᶜ,Real.exp (-(h/2)*x^2) •
      (∑m∈Finset.range (2*N),WP.coeff (f s) m*(x:ℂ)^m)
    have hM:0≤M := by dsimp [M];positivity
    have hc(m:ℕ):‖WP.coeff (f s) m‖≤M/R^m :=
      coeff_norm_le_circle_bound (f s) R M hR (hf s) (hbound s) m
    have ht:=gaussian_polynomial_outer_tail_bound (WP.coeff (f s)) M R r h hM hR hr hh hc N
    change Real.sqrt h*‖I‖≤M*D^(2*N)*Real.exp (-(h/4)*r^2)*Real.sqrt (8*Real.pi)*
      (1+(N.factorial:ℝ)*(8/h)^N) at ht
    have hfac:=gaussian_moment_tail_factor_le_one h hh N K (Nat.sub_le _ _) hsmall
    have hpow:D^(2*N)≤D^(2*(K+1)) := pow_le_pow_right₀ hD (by dsimp [N];omega)
    have ht':Real.sqrt h*‖I‖≤2*M*D^(2*(K+1))*Real.exp (-(h/4)*r^2)*Real.sqrt (8*Real.pi) := by
      apply ht.trans
      calc _ ≤ M*D^(2*(K+1))*Real.exp (-(h/4)*r^2)*Real.sqrt (8*Real.pi)*2 := by
                  gcongr
                  linarith
           _ = _ := by ring
    have hn:‖(Real.sqrt h:ℂ)/(h:ℂ)^s*I‖=(Real.sqrt h*‖I‖)/h^s := by
      simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hh,abs_of_nonneg (Real.sqrt_nonneg h)]
      ring
    change ‖(Real.sqrt h:ℂ)/(h:ℂ)^s*I‖≤_
    rw [hn]
    apply (div_le_div_of_nonneg_right ht' (pow_nonneg hh.le s)).trans_eq
    dsimp only [M,A,e]
    ring
  calc _ ≤ ∑s∈Finset.range (K+1),‖(Real.sqrt h:ℂ)/(h:ℂ)^s*
          (∫x:ℝ in (Icc (-r) r)ᶜ,Real.exp (-(h/2)*x^2) •
            (∑m∈Finset.range (2*(K+1-s)),WP.coeff (f s) m*(x:ℂ)^m))‖ := norm_sum_le _ _
       _ ≤ ∑s∈Finset.range (K+1),A*e s := Finset.sum_le_sum hterm
       _ = A*(∑s∈Finset.range (K+1),e s) := (Finset.mul_sum _ _ _).symm
       _ ≤ A*2 := mul_le_mul_of_nonneg_left (gaussian_gevrey_one_prefix_bound B h hB hh K hwindow) hA
       _ = _ := by dsimp only [A,D];ring


lemma gaussian_gevrey_one_unused_amplitude_family (f:ℕ→ℂ→ℂ) (C B r h:ℝ)
    (hC:0≤C) (hB:0≤B) (hh:0<h)
    (hbound:∀s x,x∈Icc (-r) r→‖f s (x:ℂ)‖≤C*B^s*(s.factorial:ℝ))
    (J K:ℕ) (hwindow:B*((J:ℝ)+1)/h≤1/2) :
    ‖∑n∈Finset.range (J-K),(Real.sqrt h:ℂ)/(h:ℂ)^(K+1+n)*
      (∫x:ℝ in Icc (-r) r,Real.exp (-(h/2)*x^2) • f (K+1+n) (x:ℂ))‖≤
      2*C*Real.sqrt (2*Real.pi)*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by
  let A:ℝ := C*Real.sqrt (2*Real.pi)
  have hA:0≤A := by dsimp [A];positivity
  have hterm(n:ℕ):
      ‖(Real.sqrt h:ℂ)/(h:ℂ)^(K+1+n)*
        (∫x:ℝ in Icc (-r) r,Real.exp (-(h/2)*x^2) • f (K+1+n) (x:ℂ))‖≤
        A*(B^(K+1+n)*((K+1+n).factorial:ℝ)/h^(K+1+n)) := by
    have hb:=gaussian_local_amplitude_bound (f (K+1+n))
      (C*B^(K+1+n)*((K+1+n).factorial:ℝ)) r h (by positivity) hh (hbound (K+1+n))
    let I:ℂ := ∫x:ℝ in Icc (-r) r,Real.exp (-(h/2)*x^2) • f (K+1+n) (x:ℂ)
    change Real.sqrt h*‖I‖≤_ at hb
    change ‖(Real.sqrt h:ℂ)/(h:ℂ)^(K+1+n)*I‖≤_
    have hn:‖(Real.sqrt h:ℂ)/(h:ℂ)^(K+1+n)*I‖=(Real.sqrt h*‖I‖)/h^(K+1+n) := by
      simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hh,abs_of_nonneg (Real.sqrt_nonneg h)]
      ring
    rw [hn]
    exact (div_le_div_of_nonneg_right hb (by positivity)).trans_eq (by dsimp only [A];ring)
  calc _ ≤ ∑n∈Finset.range (J-K),‖(Real.sqrt h:ℂ)/(h:ℂ)^(K+1+n)*
          (∫x:ℝ in Icc (-r) r,Real.exp (-(h/2)*x^2) • f (K+1+n) (x:ℂ))‖ := norm_sum_le _ _
       _ ≤ ∑n∈Finset.range (J-K),A*(B^(K+1+n)*((K+1+n).factorial:ℝ)/h^(K+1+n)) :=
          Finset.sum_le_sum (fun n hn=>hterm n)
       _ = A*(∑n∈Finset.range (J-K),B^(K+1+n)*((K+1+n).factorial:ℝ)/h^(K+1+n)) := (Finset.mul_sum _ _ _).symm
       _ ≤ A*(2*B^(K+1)*((K+1).factorial:ℝ)/h^(K+1)) :=
          mul_le_mul_of_nonneg_left (gaussian_gevrey_one_unused_tail B h hB hh J K hwindow) hA
       _ = _ := by dsimp only [A];ring

lemma gaussian_model_remainder_gevrey_one_bound (f:ℕ → ℂ → ℂ) (C B R r h:ℝ)
    (hC:0 ≤ C) (hB:0 ≤ B) (hR:0<R) (hr:0<r) (hrR:r ≤ R/2) (hh:0<h)
    (hf:∀s,DifferentiableOn ℂ (f s) (Metric.closedBall 0 R))
    (hbound:∀s z,z ∈ Metric.closedBall (0:ℂ) R → ‖f s z‖ ≤ C*B^s*(s.factorial:ℝ))
    (J K:ℕ) (hKJ:K ≤ J) (hwindow:B*((J:ℝ)+1)/h ≤ 1/2)
    (hsmall:8*((K:ℝ)+1) ≤ h) :
    ‖(∑s ∈ Finset.range (J+1),gaussianAmplitudeIntegral f h r s)-
        (∑s ∈ Finset.range (K+1),gaussianPolynomialAmplitude f h K s)‖ ≤
      (2*C*(Real.sqrt (4*Real.pi)+Real.sqrt (2*Real.pi)))*
        (2*max B (4/R^2))^(K+1)*((K+1).factorial:ℝ)/h^(K+1)+
      4*C*Real.sqrt (8*Real.pi)*(2*max 1 R⁻¹)^(2*(K+1))*Real.exp (-(h/4)*r^2) := by
  have hsphere:∀s z,z ∈ Metric.sphere (0:ℂ) R → ‖f s z‖ ≤ C*B^s*(s.factorial:ℝ) :=
    fun s z hz=>hbound s z (Metric.sphere_subset_closedBall hz)
  have hlocal:∀s x,x ∈ Icc (-r) r → ‖f s (x:ℂ)‖ ≤ C*B^s*(s.factorial:ℝ) := by
    intro s x hx
    apply hbound s (x:ℂ)
    rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩).trans (by linarith)
  have hwinK:B*((K:ℝ)+1)/h ≤ 1/2 := by
    apply le_trans _ hwindow
    apply div_le_div_of_nonneg_right _ hh.le
    apply mul_le_mul_of_nonneg_left _ hB
    gcongr
  have hT:=gaussian_gevrey_one_taylor_family f C B R r h hC hB hR hr hrR hh hf hsphere K
  have hO:=gaussian_gevrey_one_polynomial_tail_family f C B R r h hC hB hR hr hh hf hsphere K hwinK hsmall
  have hA:=gaussian_gevrey_one_unused_amplitude_family f C B r h hC hB hh hlocal J K hwindow
  change ‖∑s ∈ Finset.range (K+1),gaussianTaylorIntegral f h r K s‖ ≤ _ at hT
  change ‖∑s ∈ Finset.range (K+1),gaussianPolynomialTailIntegral f h r K s‖ ≤ _ at hO
  change ‖∑n ∈ Finset.range (J-K),gaussianAmplitudeIntegral f h r (K+1+n)‖ ≤ _ at hA
  have hBB:B ≤ 2*max B (4/R^2) := by
    have hm : (0:ℝ) ≤ (max B (4/R^2)) := hB.trans (le_max_left _ _)
    linarith [le_max_left B (4/R^2)]
  have hpow:B^(K+1) ≤ (2*max B (4/R^2))^(K+1) := pow_le_pow_left₀ hB hBB _
  have hA':‖∑n ∈ Finset.range (J-K),gaussianAmplitudeIntegral f h r (K+1+n)‖ ≤
      2*C*Real.sqrt (2*Real.pi)*(2*max B (4/R^2))^(K+1)*((K+1).factorial:ℝ)/h^(K+1) := by
    apply hA.trans
    gcongr
  rw [gaussian_model_remainder_identity f h r R hh hR (by linarith) J K hKJ hf]
  calc _ ≤ ‖∑s ∈ Finset.range (K+1),gaussianTaylorIntegral f h r K s‖+
          ‖∑s ∈ Finset.range (K+1),gaussianPolynomialTailIntegral f h r K s‖+
          ‖∑n ∈ Finset.range (J-K),gaussianAmplitudeIntegral f h r (K+1+n)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
       _ ≤ (2*C*Real.sqrt (4*Real.pi))*(2*max B (4/R^2))^(K+1)*((K+1).factorial:ℝ)/h^(K+1)+
            4*C*Real.sqrt (8*Real.pi)*(2*max 1 R⁻¹)^(2*(K+1))*Real.exp (-(h/4)*r^2)+
            2*C*Real.sqrt (2*Real.pi)*(2*max B (4/R^2))^(K+1)*((K+1).factorial:ℝ)/h^(K+1) :=
          add_le_add (add_le_add hT hO) hA'
       _ = _ := by ring

lemma gaussian_model_coefficients_gevrey_one (f:ℕ → ℂ → ℂ) (C B R:ℝ)
    (hC:0 ≤ C) (hB:0 ≤ B) (hR:0<R)
    (hf:∀s,DifferentiableOn ℂ (f s) (Metric.closedBall 0 R))
    (hbound:∀s z,z ∈ Metric.sphere (0:ℂ) R → ‖f s z‖ ≤ C*B^s*(s.factorial:ℝ)) (j:ℕ) :
    ‖gaussianModelCoefficient f j‖ ≤ C*(2*max B (2/R^2))^j*(j.factorial:ℝ) := by
  let D:ℝ:=2/R^2
  let E:ℝ:=max B D
  have hD:0 ≤ D := by dsimp[D];positivity
  have hE:0 ≤ E := hB.trans (le_max_left _ _)
  have hterm(s:ℕ)(hs:s ∈ Finset.range (j+1)):
      ‖WP.coeff (f s) (2*(j-s))*(Nat.doubleFactorial (2*(j-s)-1):ℂ)‖ ≤ C*E^j*(j.factorial:ℝ) := by
    let a:ℕ:=j-s
    have hplus:s+a=j := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
    have hc:=coeff_norm_le_circle_bound (f s) R (C*B^s*(s.factorial:ℝ)) hR (hf s) (hbound s) (2*a)
    have hd:=doubleFactorial_even_sub_one_bound a
    have heq:(C*B^s*(s.factorial:ℝ)/R^(2*a))*((2:ℝ)^a*(a.factorial:ℝ))=
        C*(B^s*D^a)*((s.factorial:ℝ)*(a.factorial:ℝ)) := by
      dsimp only [D]
      rw [div_pow,pow_mul]
      ring
    have hp:B^s*D^a ≤ E^j := by
      calc _ ≤ E^s*E^a := by
                  exact mul_le_mul (pow_le_pow_left₀ hB (le_max_left B D) s)
                    (pow_le_pow_left₀ hD (le_max_right B D) a) (by positivity) (by positivity)
           _ = _ := by rw [←pow_add,hplus]
    have hfac:=factorial_convolution s a
    rw [hplus] at hfac
    calc _ = ‖WP.coeff (f s) (2*a)‖*(Nat.doubleFactorial (2*a-1):ℝ) := by
                simp only [norm_mul,Complex.norm_natCast];rfl
         _ ≤ (C*B^s*(s.factorial:ℝ)/R^(2*a))*((2:ℝ)^a*(a.factorial:ℝ)) :=
              mul_le_mul hc hd (by positivity) (by positivity)
         _ = _ := heq
         _ ≤ _ := by gcongr
  unfold gaussianModelCoefficient
  calc _ ≤ ∑s ∈ Finset.range (j+1),‖WP.coeff (f s) (2*(j-s))*(Nat.doubleFactorial (2*(j-s)-1):ℂ)‖ := norm_sum_le _ _
       _ ≤ ∑s ∈ Finset.range (j+1),C*E^j*(j.factorial:ℝ) := Finset.sum_le_sum hterm
       _ = ((j+1:ℕ):ℝ)*(C*E^j*(j.factorial:ℝ)) := by simp
       _ ≤ (2:ℝ)^j*(C*E^j*(j.factorial:ℝ)) := by
         apply mul_le_mul_of_nonneg_right _ (by positivity)
         exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=j))
       _ = _ := by dsimp only [E,D];rw [mul_pow];ring



/-- Actual finite Gaussian integrals have a pure Gevrey-one remainder on a
linear extraction-order window. The fixed spatial radius is independent of h,
J and K, and the input amplitude family and its coefficients stay unchanged. -/
lemma gaussian_model_uniform_gevrey_one_linear_window (C B R r : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R / 2) :
    ∃ A E c H : ℝ, 0 < A ∧ 0 < E ∧ 0 < c ∧ 0 < H ∧
      ∀ f : ℕ → ℂ → ℂ,
      (∀ s, DifferentiableOn ℂ (f s) (Metric.closedBall 0 R)) →
      (∀ s z, z ∈ Metric.closedBall (0 : ℂ) R → ‖f s z‖ ≤ C * B ^ s * (s.factorial : ℝ)) →
      ∀ h : ℝ, H ≤ h → ∀ J K : ℕ, K ≤ J → B * ((J : ℝ) + 1) / h ≤ 1 / 2 →
        (K : ℝ) ≤ c * h →
      ‖(∑ s ∈ Finset.range (J + 1), gaussianAmplitudeIntegral f h r s) -
        (∑ s ∈ Finset.range (K + 1), gaussianPolynomialAmplitude f h K s)‖ ≤
        A * E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1) := by
  let D : ℝ := 2 * max 1 R⁻¹
  let b : ℝ := r ^ 2 / 4
  have hD : 1 ≤ D := by dsimp [D]; linarith [le_max_left (1 : ℝ) R⁻¹]
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨c₀, hc₀, htail⟩ := linear_order_exponential_absorption D b hD hb
  let c : ℝ := min c₀ (1 / 16)
  let E₀ : ℝ := 2 * max B (4 / R ^ 2)
  let E : ℝ := E₀ + (b / 2)⁻¹
  let A₀ : ℝ := 2 * C * (Real.sqrt (4 * Real.pi) + Real.sqrt (2 * Real.pi))
  let A₁ : ℝ := 4 * C * Real.sqrt (8 * Real.pi) * D ^ 2
  let A : ℝ := A₀ + A₁ + 1
  have hE₀ : 0 < E₀ := by dsimp [E₀]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, E, c, 16, hA, hE, lt_min hc₀ (by norm_num), by norm_num, ?_⟩
  intro f hf hbound h hh16 J K hKJ hwindow hK
  have hh : 0 < h := by linarith
  have hsmall : 8 * ((K : ℝ) + 1) ≤ h := by
    have hk := hK.trans (mul_le_mul_of_nonneg_right (min_le_right c₀ (1 / 16)) hh.le)
    nlinarith
  have hK₀ : (K : ℝ) ≤ c₀ * h :=
    hK.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
  have he := gaussian_model_remainder_gevrey_one_bound f C B R r h hC hB hR hr hrR hh
    hf hbound J K hKJ hwindow hsmall
  have ht := htail h hh.le K hK₀
  have ht' : D ^ (2 * (K + 1)) * Real.exp (-(h / 4) * r ^ 2) ≤
      D ^ 2 * Real.exp (-(b / 2) * h) := by
    have hphase : -(h / 4) * r ^ 2 = -b * h := by dsimp [b]; ring
    rw [hphase]
    exact ht
  have hg := exp_neg_linear_gevrey_one_bound (b / 2) h (half_pos hb) hh (K + 1)
  have hE₀E : E₀ ≤ E := by
    dsimp [E]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (half_pos hb).le)
  have hEiE : (b / 2)⁻¹ ≤ E := by dsimp [E]; linarith
  have htailbound : 4 * C * Real.sqrt (8 * Real.pi) * D ^ (2 * (K + 1)) *
      Real.exp (-(h / 4) * r ^ 2) ≤
        A₁ * (E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) := by
    calc
      _ = (4 * C * Real.sqrt (8 * Real.pi)) *
          (D ^ (2 * (K + 1)) * Real.exp (-(h / 4) * r ^ 2)) := by ring
      _ ≤ (4 * C * Real.sqrt (8 * Real.pi)) *
          (D ^ 2 * Real.exp (-(b / 2) * h)) := by gcongr
      _ = A₁ * Real.exp (-(b / 2) * h) := by dsimp [A₁]; ring
      _ ≤ A₁ * ((b / 2)⁻¹ ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) :=
        mul_le_mul_of_nonneg_left hg hA₁
      _ ≤ _ := by gcongr
  change _ ≤ A₀ * E₀ ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1) +
    4 * C * Real.sqrt (8 * Real.pi) * D ^ (2 * (K + 1)) *
      Real.exp (-(h / 4) * r ^ 2) at he
  apply he.trans
  calc
    _ ≤ A₀ * E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1) +
        A₁ * (E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) := by
      apply add_le_add _ htailbound
      gcongr
    _ = (A₀ + A₁) * (E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1)) := by ring
    _ ≤ _ := by
      have hp : 0 ≤ E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1) := by positivity
      have hcA : A₀ + A₁ ≤ A := by dsimp [A]; linarith
      convert mul_le_mul_of_nonneg_right hcA hp using 1; ring

lemma gaussian_model_gevrey_one_linear_window (f : ℕ → ℂ → ℂ) (C B R r : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R / 2)
    (hf : ∀ s, DifferentiableOn ℂ (f s) (Metric.closedBall 0 R))
    (hbound : ∀ s z, z ∈ Metric.closedBall (0 : ℂ) R →
      ‖f s z‖ ≤ C * B ^ s * (s.factorial : ℝ)) :
    ∃ A E c H : ℝ, 0 < A ∧ 0 < E ∧ 0 < c ∧ 0 < H ∧
      ∀ h : ℝ, H ≤ h → ∀ J K : ℕ, K ≤ J → B * ((J : ℝ) + 1) / h ≤ 1 / 2 →
        (K : ℝ) ≤ c * h →
      ‖(∑ s ∈ Finset.range (J + 1), gaussianAmplitudeIntegral f h r s) -
        (∑ s ∈ Finset.range (K + 1), gaussianPolynomialAmplitude f h K s)‖ ≤
        A * E ^ (K + 1) * ((K + 1).factorial : ℝ) / h ^ (K + 1) := by
  obtain ⟨A, E, c, H, hA, hE, hc, hH, herr⟩ :=
    gaussian_model_uniform_gevrey_one_linear_window C B R r hC hB hR hr hrR
  exact ⟨A, E, c, H, hA, hE, hc, hH, herr f hf hbound⟩

end WP.Analysis.V5
