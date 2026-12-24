import Papers.WP.Proof.HigherOrder.V5SourceActualPrefactors

set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.Analysis.V5 WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma source_scaled_fourier_eq_actual (P : PsiTheory) (g p k : ℕ) (x σ : ℝ)
    (hσ : σ=Real.sqrt ((complexity g p:ℝ)*euler Psi x))
    (hroot : (k:ℝ)=(complexity g p:ℝ)*Psi x) :
    scaledCenteredFourier (sourceCirclePGF (sourceMarkedFunction P g p) x) (k:ℝ) σ =
      scaledMarkedFourier P g p x := by
  unfold sourceCirclePGF sourceMarkedFunction scaledMarkedFourier markedPGF
  rw [hσ,hroot]

/-- A single explicit constant absorbs the central window length and both
actual comparison errors. All source and coefficient normalizations are exact. -/
lemma actual_source_central_coefficient_transfer (P : PsiTheory) (g p k : ℕ)
    (hp : 1 ≤ p) (hs : Stable g p) (hk : 1 ≤ k)
    (x τ b aTail a0 Cp Ct Cr D : ℝ)
    (hh1 : 1 ≤ (complexity g p:ℝ)) (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hroot : (k:ℝ)=(complexity g p:ℝ)*Psi x)
    (hτ : 0 < τ) (hb : 0 < b) (_haTail : 0 < aTail) (_ha0 : 0 < a0)
    (hCp : 0 ≤ Cp) (hCt : 0 ≤ Ct) (hCr : 0 ≤ Cr) (hD : 0 ≤ D)
    (M : ℂ → ℂ) (hMx : M x ≠ 0)
    (hperiod : τ*Real.sqrt (complexity g p:ℝ) ≤ Real.pi*Real.sqrt ((complexity g p:ℝ)*euler Psi x))
    (hM : IntervalIntegrable (fun t : ℝ => sourceCentered M x
      (Real.sqrt ((complexity g p:ℝ)*euler Psi x)) k ((t:ℂ)*Complex.I)) volume
      (-(τ*Real.sqrt (complexity g p:ℝ))) (τ*Real.sqrt (complexity g p:ℝ)))
    (hpoint : ∀ t ∈ Icc (-(τ*Real.sqrt (complexity g p:ℝ))) (τ*Real.sqrt (complexity g p:ℝ)),
      ‖sourceCentered (sourceMarkedFunction P g p) x (Real.sqrt ((complexity g p:ℝ)*euler Psi x)) k ((t:ℂ)*Complex.I)-
        sourceCentered M x (Real.sqrt ((complexity g p:ℝ)*euler Psi x)) k ((t:ℂ)*Complex.I)‖ ≤
          Cp*Real.exp (-b*(complexity g p:ℝ)))
    (htail : (∫ t : ℝ in (Icc (-(τ*Real.sqrt (complexity g p:ℝ))) (τ*Real.sqrt (complexity g p:ℝ)))ᶜ,
      ‖scaledMarkedFourier P g p x t‖) ≤ Ct*Real.exp (-aTail*(complexity g p:ℝ)))
    (hfull : (∫ t : ℝ, ‖scaledMarkedFourier P g p x t‖) ≤ Ct)
    (hB : ‖M x/((x:ℂ)^k*(Real.sqrt ((complexity g p:ℝ)*euler Psi x):ℂ)*(extractionQ g p k:ℂ))‖ ≤ D)
    (hreal : ‖sourceMarkedFunction P g p x/M x-1‖ ≤ Cr*Real.exp (-a0*(complexity g p:ℝ))) :
    let h : ℝ := complexity g p
    let σ := Real.sqrt (h*euler Psi x)
    let T := τ*Real.sqrt h
    let a := min a0 (min aTail (b/2))
    ‖WP.coeff (sourceMarkedFunction P g p) k-
      (x:ℂ)⁻¹^k/(2*(Real.pi:ℂ)*(σ:ℂ))*(∫ t : ℝ in -T..T,
        Complex.exp (-Complex.I*(k:ℂ)*(t:ℂ)/(σ:ℂ))*
          M ((x:ℂ)*Complex.exp (Complex.I*(t:ℂ)/(σ:ℂ))))‖ ≤
      (D*(Cr*Ct+Ct+4*τ*Cp/b)/(2*Real.pi))*extractionQ g p k*Real.exp (-a*h) := by
  dsimp only
  let h : ℝ := complexity g p
  let σ : ℝ := Real.sqrt (h*euler Psi x)
  let T : ℝ := τ*Real.sqrt h
  let a : ℝ := min a0 (min aTail (b/2))
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hh (physical_mean_variance_positive x hx).2)
  have hT : 0 ≤ T := by dsimp only [T];positivity
  have hQ := extractionQ_pos_at_positive_saddle g p k hs x hh hk hx hroot
  have hFx : sourceMarkedFunction P g p x ≠ 0 := by
    rw [source_marked_function_physical P g p x ⟨hx.1.le,hx.2⟩]
    exact Complex.ofReal_ne_zero.mpr (markedF_positive_cusp_weight P g p hp hs x ⟨hx.1.le,hx.2⟩).ne'
  have hAB := source_value_prefactor_difference (sourceMarkedFunction P g p x) (M x)
    ((x:ℂ)^k*(σ:ℂ)*(extractionQ g p k:ℂ)) D (Cr*Real.exp (-a0*h)) hD hMx hB hreal
  have hpoint' (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖scaledMarkedFourier P g p x t-sourceCentered M x σ k ((t:ℂ)*Complex.I)‖ ≤ Cp*Real.exp (-b*h) := by
    rw [scaledMarkedFourier_eq_centered_on_period P g p k x t hroot (by constructor <;> linarith [ht.1,ht.2])]
    rw [←source_centered_marked_eq,mul_comm Complex.I (t:ℂ)]
    exact hpoint t ht
  have hcmp := source_central_coefficient_error (sourceMarkedFunction P g p) M x xCritical σ T k
    (extractionQ g p k:ℂ) hx.1 hx.2 hσ hT (Complex.ofReal_ne_zero.mpr hQ.ne') hFx hMx
    (marked_generating_analytic_disk P g p) (Cp*Real.exp (-b*h)) (Ct*Real.exp (-aTail*h)) Ct D
    (D*(Cr*Real.exp (-a0*h)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -T≤T)).mp hM)
    (by rw [source_scaled_fourier_eq_actual P g p k x σ rfl hroot];exact hpoint')
    (by rw [source_scaled_fourier_eq_actual P g p k x σ rfl hroot];exact htail)
    (by rw [source_scaled_fourier_eq_actual P g p k x σ rfl hroot];exact hfull) hB hAB
  have habsorb : 2*T*(Cp*Real.exp (-b*h)) ≤ (4*τ*Cp/b)*Real.exp (-(b/2)*h) := by
    have he := mul_le_mul_of_nonneg_left (linear_sqrt_exponential_bound b h hb hh1)
      (show 0≤2*τ*Cp by positivity)
    dsimp only [T]
    convert! he using 1 <;> ring
  have ha0' : a ≤ a0 := min_le_left _ _
  have hat' : a ≤ aTail := (min_le_right _ _).trans (min_le_left _ _)
  have hab' : a ≤ b/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hdecay (u : ℝ) (hu : a ≤ u) : Real.exp (-u*h) ≤ Real.exp (-a*h) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hu hh.le])
  have htotal : ((D*(Cr*Real.exp (-a0*h)))*Ct+D*(Ct*Real.exp (-aTail*h)+2*T*(Cp*Real.exp (-b*h))))/(2*Real.pi) ≤
      (D*(Cr*Ct+Ct+4*τ*Cp/b)/(2*Real.pi))*Real.exp (-a*h) := by
    have h0 := mul_le_mul_of_nonneg_left (hdecay a0 ha0') (show 0≤D*Cr*Ct by positivity)
    have ht := mul_le_mul_of_nonneg_left (hdecay aTail hat') hCt
    have hc := habsorb.trans (mul_le_mul_of_nonneg_left (hdecay (b/2) hab') (by positivity : 0≤4*τ*Cp/b))
    have hsum := mul_le_mul_of_nonneg_left (add_le_add ht hc) hD
    have h0' : D*(Cr*Real.exp (-a0*h))*Ct ≤ D*Cr*Ct*Real.exp (-a*h) := by
      convert! h0 using 1;ring
    apply (div_le_div_of_nonneg_right (add_le_add h0' hsum) (by positivity : 0≤2*Real.pi)).trans_eq
    ring
  have hbnd := hcmp.trans htotal
  rw [←sub_div,norm_div,Complex.norm_of_nonneg hQ.le] at hbnd
  have he := (div_le_iff₀ hQ).mp hbnd
  convert! he using 1;ring

end WP.HigherOrder.V5
