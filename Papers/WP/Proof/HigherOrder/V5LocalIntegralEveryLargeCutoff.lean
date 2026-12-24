import Papers.WP.Proof.HigherOrder.V5FiniteModelPointwiseComparison
import Papers.WP.Proof.Volumes.MarkedFourierIntegralTail
import Papers.WP.Proof.Volumes.BoundaryTiltContinuity
noncomputable section
namespace WP.HigherOrder.V5
open Set MeasureTheory

lemma local_integral_every_large_cutoff (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ Amin : ℝ, 1 ≤ Amin ∧ ∀ A : ℝ, Amin ≤ A →
      ∃ K : ℕ, ∃ C0 C H : ℝ, 0 < C0 ∧ 0 < C ∧ 1 < H ∧
        ∀ g k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
        ∀ x ∈ Ioo (0:ℝ) xCritical, (k:ℝ)=(complexity g p:ℝ)*Psi x →
        C0*Real.log (complexity g p:ℝ) ≤ min (complexity g p:ℝ) (k:ℝ) →
          let h:ℝ := complexity g p
          let T := Real.sqrt (A*Real.log h)
          T^2=A*Real.log h ∧
          ∃ F:ℂ→ℂ, IsLocalFiniteMarkedModel P g p k K x (16*T) F ∧
            ‖((Real.sqrt (h*euler Psi x)*cuspMass P g p k x:ℝ):ℂ)-
              (2*Real.pi:ℂ)⁻¹*(∫ t:ℝ in Icc (-T) T,F (Complex.I*(t:ℂ)))‖ ≤ C/h^2 := by
  obtain ⟨D,hD,hpoint⟩ := finite_model_pointwise_comparison_proved P p hp
  obtain ⟨ct,Ct,hct,hCt,htail⟩ := WP.Analysis.actual_marked_fourier_integral_tails P
  let Amin:ℝ := max 1 (3/ct)
  refine ⟨Amin,le_max_left _ _,?_⟩
  intro A hAmin
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hAmin
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hcA : 3 ≤ ct*A := by
    have hh : 3/ct ≤ A := (le_max_right _ _).trans hAmin
    exact (div_le_iff₀ hct).mp hh |>.trans_eq (mul_comm _ _)
  obtain ⟨K,hK⟩ := exists_nat_ge (2*(D*A+4))
  obtain ⟨Cp,Hr,C0r,hCp,hHr,hC0r,hP⟩ := hpoint K A hA
  let C0 : ℝ := max C0r A
  let C : ℝ := (Ct+2*Cp)/(2*Real.pi)
  let H : ℝ := max Hr 33
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨K,C0,C,H,hC0r.trans_le (le_max_left _ _),hC,
    lt_of_lt_of_le (by norm_num : (1:ℝ)<33) (le_max_right _ _),?_⟩
  intro g k hs hg x hx hk hw
  dsimp only
  let h:ℝ := complexity g p
  let T:ℝ := Real.sqrt (A*Real.log h)
  have hh33 : 33 ≤ h := (le_max_right Hr 33).trans hg
  have hh1 : 1 ≤ h := by linarith
  have hh : 0 < h := by linarith
  have hl : 0 ≤ Real.log h := Real.log_nonneg hh1
  have hT0 : 0 < T := Real.sqrt_pos.mpr (mul_pos hA (Real.log_pos (by linarith)))
  have hsq : T^2=A*Real.log h := Real.sq_sqrt (mul_nonneg hA.le hl)
  have hwA : A*Real.log h ≤ min h (k:ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right C0r A) hl).trans hw
  have hTh : T^2 ≤ h := hsq.trans_le (hwA.trans (min_le_left _ _))
  have hTk : T^2 ≤ (k:ℝ) := hsq.trans_le (hwA.trans (min_le_right _ _))
  have hTleh : T ≤ h := (Real.le_sqrt_of_sq_le hTh).trans (Real.sqrt_le_self_iff.mpr (Or.inr hh1))
  obtain ⟨F,hF,hPF⟩ := hP g k hs ((le_max_left Hr 33).trans hg) x hx hk
    ((mul_le_mul_of_nonneg_right (le_max_left C0r A) hl).trans hw)
  have hexp : -((K:ℝ)+1)/2+D*A ≤ -4 := by linarith
  have hE (t:ℝ) (ht:|t|≤T) :
      ‖centeredMarkedGenerating P g p k x (Real.sqrt (h*euler Psi x))
        (Complex.I*(t:ℂ))-F (Complex.I*(t:ℂ))‖ ≤ Cp/h^4 := by
    have hhP := hPF t ht
    have hpw : Real.rpow h (-((K:ℝ)+1)/2+D*A) ≤ 1/h^4 := by
      calc
        _ ≤ h^(-4:ℝ) := Real.rpow_le_rpow_of_exponent_le hh1 hexp
        _ = _ := by
          have he : h^(-4:ℝ)=h^(-4:ℤ) := Real.rpow_neg_natCast h 4
          exact he.trans (by rw [zpow_neg];exact (one_div _).symm)
    have he := hhP.trans (mul_le_mul_of_nonneg_left hpw hCp.le)
    simpa only [WP.realCenteredMarkedGenerating,centeredMarkedGenerating,Complex.ofReal_natCast,
      markedPGF,h,mul_comm (Complex.I) (t:ℂ),div_eq_mul_inv,one_mul] using he
  have hperiod : T ≤ Real.pi*Real.sqrt (h*euler Psi x) := by
    have hv := WP.BoundaryConvolution.boundary_variance_ge_mean x hx
    have hprod : (k:ℝ) ≤ h*euler Psi x := by rw [hk];exact mul_le_mul_of_nonneg_left hv hh.le
    have htroot : T ≤ Real.sqrt (h*euler Psi x) := Real.le_sqrt_of_sq_le (hTk.trans hprod)
    exact htroot.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith [Real.one_le_pi_div_two] : (1:ℝ) ≤ Real.pi))
  have hR : (∫ t:ℝ in (Icc (-T) T)ᶜ,‖scaledMarkedFourier P g p x t‖) ≤ Ct/h^3 := by
    have hhNat : 32 ≤ complexity g p := by
      have hr : (32:ℝ) ≤ (complexity g p:ℝ) := by change (32:ℝ) ≤ h; linarith
      exact_mod_cast hr
    have ht := (htail g p hp hs hhNat x hx).2 T hT0.le hTh
    exact ht.trans ((mul_le_mul_of_nonneg_left
      (WP.Analysis.local_comparison_gaussian_tail A ct h hA hct hh1 hcA) hCt.le).trans_eq (by ring))
  have hi := local_comparison_fourier_transfer P g p k hp hs (by have hr : (0:ℝ) < (complexity g p:ℝ) := hh; exact_mod_cast hr)
    x hx hk F T (Cp/h^4) (Ct/h^3) hT0
    (hF.1.mono (Metric.ball_subset_ball (by linarith))) hperiod (fun t ht => hE t (abs_le.mpr ht)) hR
  refine ⟨hsq,F,hF,?_⟩
  have hnum : Ct/h^3+2*T*(Cp/h^4) ≤ (Ct+2*Cp)/h^2 := by
    have hpow : h^2 ≤ h^3 := by
      simpa only [pow_two,pow_succ,mul_one] using mul_le_mul_of_nonneg_left hh1 (sq_nonneg h)
    have htailpow : Ct/h^3 ≤ Ct/h^2 := div_le_div_of_nonneg_left hCt.le (by positivity) hpow
    have hlocal : 2*T*(Cp/h^4) ≤ 2*Cp/h^2 := by
      have hbase := mul_le_mul_of_nonneg_right hTleh (show 0≤2*Cp/h^4 by positivity)
      have he : h*(2*Cp/h^4)=2*Cp/h^3 := by field_simp
      have hr := div_le_div_of_nonneg_left (show 0≤2*Cp by positivity) (show 0<h^2 by positivity) hpow
      calc
        _ = T*(2*Cp/h^4) := by ring
        _ ≤ h*(2*Cp/h^4) := hbase
        _ = 2*Cp/h^3 := he
        _ ≤ _ := hr
    exact (add_le_add htailpow hlocal).trans_eq (by ring)
  have hf := (div_le_div_of_nonneg_right hnum (by positivity : 0≤2*Real.pi)).trans_eq (show (Ct+2*Cp)/h^2/(2*Real.pi)=C/h^2 by dsimp [C];ring)
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,h,T] using hi.trans hf
end WP.HigherOrder.V5
