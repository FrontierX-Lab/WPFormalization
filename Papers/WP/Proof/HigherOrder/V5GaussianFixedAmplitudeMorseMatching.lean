import Papers.WP.Proof.HigherOrder.V5GaussianSingleAmplitudeModel

set_option maxHeartbeats 6000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- Fixed-s CG2 matching uses the genuine stationary integral. All orders in
this lemma are fixed before the asymptotic threshold; it supplies an exact
coefficient identity, never a substitute growing-order G1 estimate. -/
lemma gaussian_fixed_amplitude_morse_matching (P : PsiTheory) (p s : ℕ) (x : ℝ)
    (S B β Γ Ui W : ℂ → ℂ)
    (hS : AnalyticAt ℂ S (x:ℂ)) (hB : AnalyticAt ℂ B (x:ℂ))
    (hSr : (fun t : ℝ => S (t:ℂ))=ᶠ[𝓝 x] (fun t : ℝ => (extractionS t:ℂ)))
    (hBr : (fun t : ℝ => B (t:ℂ))=ᶠ[𝓝 x] (fun t : ℝ => (Real.log (extractionB p t):ℂ)))
    (hvar : 0 < euler Psi x) (hβ : AnalyticAt ℂ β 0) (hβ0 : β 0=0)
    (hfac : extractionStationaryPhase S x=ᶠ[𝓝 0] (fun u : ℂ => u^2*(β u-(1/2:ℂ))))
    (hΓ : AnalyticAt ℂ Γ (x:ℂ))
    (hΓr : (fun t : ℝ => Γ (t:ℂ))=ᶠ[𝓝 x]
      (fun t : ℝ => (markedCoefficient P p s (inverseY t):ℂ)))
    (hUi : AnalyticAt ℂ Ui 0) (hW : AnalyticAt ℂ W 0) (hUi0 : Ui 0=0)
    (hconj : ∀ᶠ u : ℂ in 𝓝 0, Ui (W u)=u ∧ extractionStationaryPhase S x (Ui u)= -u^2/2)
    (ρ Cw : ℝ) (hρ : 0 < ρ) (hCw : 0 < Cw)
    (hclose : ∀ u : ℂ, ‖u‖ < ρ → ‖W u-u‖ ≤ Cw*‖u‖^2) (m : ℕ) :
    iteratedDeriv (2*m) (extractionMorseGermAmplitude B (fun _ => Γ) x Ui 0) 0/
      ((2:ℂ)^m*(m.factorial:ℂ))=(fixedAmplitudeCG2Coefficient P p s m x:ℂ) := by
  let φ : ℂ → ℂ := extractionStationaryPhase S x
  let a : ℕ → ℂ → ℂ := extractionPremorseGermAmplitude B (fun _ => Γ) x
  let b : ℂ → ℂ := extractionMorseGermAmplitude B (fun _ => Γ) x Ui 0
  let c : ℂ := Complex.I/(Real.sqrt (euler Psi x):ℂ)
  have harg : AnalyticAt ℂ (fun u : ℂ => (x:ℂ)*Complex.exp (c*u)) 0 := by fun_prop
  have harg0 : (x:ℂ)*Complex.exp (c*0)=(x:ℂ) := by simp
  have hφ : AnalyticAt ℂ φ 0 :=
    (((hS.comp_of_eq harg harg0).sub analyticAt_const).sub (by fun_prop))
  have ha (j : ℕ) : AnalyticAt ℂ (a j) 0 :=
    ((hB.comp_of_eq harg harg0).sub analyticAt_const).cexp.mul (hΓ.comp_of_eq harg harg0)
  obtain ⟨r0,Rm,Sm,M,hr0,hr0Rm,hr0Sm,hM,hφd,hUid,hmap,hphase,hamp,_hend⟩ :=
    fixed_morse_finite_amplitude_cut_data_all_radii φ Ui W a 0 hφ hUi hW hUi0
      (fun j _hj => ha j) hconj ρ Cw hρ hCw hclose
  have hRm : 0 < Rm := by linarith only [hr0,hr0Rm]
  obtain ⟨rc,hrc,hcompare⟩ := fixed_morse_finite_amplitude_integral_comparison φ Ui W a 0 hφ hUi hW hUi0
    (fun j _hj => ha j) hconj ρ Cw hρ hCw hclose
  obtain ⟨Rf,hRf,hfactor⟩ := Metric.eventually_nhds_iff.mp hfac
  let cap : ℝ := min (4*r0) (min (4*rc) (min Rm Rf))
  have hcap : 0 < cap := lt_min (by positivity) (lt_min (by positivity) (lt_min hRm hRf))
  obtain ⟨A,R,hR,hRcap,hA,hraw⟩ := gaussian_fixed_stationary_integral_expansion P p s x S B β Γ
    hS hB hSr hBr hvar hβ hβ0 hfac hΓ hΓr cap hcap
  let r : ℝ := R/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hr0le : r ≤ r0 := by have he := hRcap.trans (min_le_left _ _); dsimp [r]; linarith only [he]
  have hrcle : r ≤ rc := by
    have he := hRcap.trans ((min_le_right _ _).trans (min_le_left _ _)); dsimp [r]; linarith only [he]
  have hRleRm : R ≤ Rm := hRcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRleRf : R ≤ Rf := hRcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrSm : r < Sm := hr0le.trans_lt hr0Sm
  have hAsum (τ u : ℂ) : A (τ,u)=∑ j ∈ Finset.range (0+1),τ^(2*j)*a j u := by
    rw [hA]
    simp only [zero_add,Finset.sum_range_one,Nat.mul_zero,pow_zero,one_mul]
    rfl
  have hfacr (u : ℝ) (hu : u ∈ Icc (-r) r) : φ (u:ℂ)=(u:ℂ)^2*(β (u:ℂ)-(1/2:ℂ)) := by
    apply hfactor
    rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    have he : |u| ≤ r := abs_le.mpr ⟨by linarith only [hu.1],hu.2⟩
    dsimp [r] at he
    linarith only [he,hRleRf,hR]
  let Rp : ℝ := Rm/2
  have hRp : 0 < Rp := half_pos hRm
  have hRpRm : Rp < Rm := by dsimp [Rp]; linarith only [hRm]
  have hrRp : r ≤ Rp/2 := by dsimp [r,Rp]; linarith only [hRleRm]
  have hbd : DifferentiableOn ℂ b (Metric.closedBall 0 Rp) := by
    intro w hw
    have hwR : w ∈ Metric.ball (0:ℂ) Rm := (Metric.closedBall_subset_ball hRpRm) hw
    have hUw := hUid.analyticAt (Metric.isOpen_ball.mem_nhds hwR)
    have haw : AnalyticAt ℂ (a 0) (Ui w) :=
      (hamp 0 le_rfl).1.analyticAt (Metric.isOpen_ball.mem_nhds (hmap hwR))
    exact ((haw.comp hUw).mul hUw.deriv).differentiableAt.differentiableWithinAt
  have hbb (w : ℂ) (hw : w ∈ Metric.closedBall (0:ℂ) Rp) : ‖b w‖ ≤ M :=
    (hamp 0 le_rfl).2 w ((Metric.closedBall_subset_ball hRpRm) hw)
  let F : ℝ → ℂ := rawScaledGaussianIntegral β A R
  let G : ℝ → ℂ := fun h => (Real.sqrt h:ℂ)*(∫ w : ℝ in Icc (-r) r,Real.exp (-(h/2)*w^2) • b w)
  have hFphysical (h : ℝ) (hh : 0 < h) : F h=(Real.sqrt h:ℂ)*
      (∫ u : ℝ in -r..r,Complex.exp ((h:ℂ)*φ u)*a 0 u) := by
    have he := stationary_finite_model_rescaling φ β A a 0 R h Sm hR hh hrSm hφd
      (fun j _hj => (hamp j (by omega)).1) hAsum hfacr
    simpa only [F,rawScaledGaussianIntegral,r,zero_add,Finset.sum_range_one,pow_zero,div_one] using he
  have hGphysical (h : ℝ) : G h=(Real.sqrt h:ℂ)*
      (∫ u : ℝ in -r..r,Complex.exp (-(h:ℂ)/2*(u:ℂ)^2)*b u) := by
    have he := gaussian_interval_weighted_integral_eq (fun u : ℝ => b u) h r hr.le
    have hi : (∫ u : ℝ in -r..r,Complex.exp (-(h:ℂ)*(u:ℂ)^2/2)*b u)=
        ∫ u : ℝ in -r..r,Complex.exp (-(h:ℂ)/2*(u:ℂ)^2)*b u := by
      apply intervalIntegral.integral_congr
      intro u _hu
      apply congrArg (fun v : ℂ => Complex.exp v*b u)
      ring
    exact congrArg (fun I : ℂ => (Real.sqrt h:ℂ)*I) (he.symm.trans hi)
  obtain ⟨D,ε,hD,hε,hcomparison⟩ := hcompare r ⟨hr,hrcle⟩
  have hcomp : ∃ D ε H : ℝ, 0 < D ∧ 0 < ε ∧ 0 < H ∧ ∀ h : ℝ, H ≤ h →
      ‖F h-G h‖ ≤ D*Real.sqrt h*Real.exp (-(ε*h)) := by
    refine ⟨D,ε,1,hD,hε,by norm_num,?_⟩
    intro h hh1
    have hh : 0 < h := zero_lt_one.trans_le hh1
    rw [hFphysical h hh,hGphysical h,←mul_sub,norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg h)]
    have he := hcomparison h hh1
    simp only [zero_add,Finset.sum_range_one,pow_zero,div_one] at he
    exact (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg h)).trans_eq (by ring)
  let v : ℂ := (Real.sqrt (2*Real.pi):ℂ)
  let ca : ℕ → ℂ := fun j => v*(fixedAmplitudeCG2Coefficient P p s j x:ℂ)
  let cb : ℕ → ℂ := fun j => v*(iteratedDeriv (2*j) b 0/((2:ℂ)^j*(j.factorial:ℂ)))
  have hpre : ∀ K ≤ m, ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ h : ℝ, H ≤ h →
      ‖F h-∑ j ∈ Finset.range (K+1),ca j/(h:ℂ)^j‖ ≤ C/h^(K+1) := by
    intro K _hKm
    obtain ⟨C,H,hC,hH,herror⟩ := hraw K
    refine ⟨C,H,hC,hH,?_⟩
    intro h hhH
    have he := herror h hhH
    simpa only [ca,v,Finset.mul_sum,mul_div_assoc] using he
  have hpost : ∀ K ≤ m, ∃ C H : ℝ, 0 < C ∧ 0 < H ∧ ∀ h : ℝ, H ≤ h →
      ‖G h-∑ j ∈ Finset.range (K+1),cb j/(h:ℂ)^j‖ ≤ C/h^(K+1) := by
    intro K _hKm
    obtain ⟨C,H,hC,hH,herror⟩ := gaussian_single_amplitude_fixed_order b M Rp r hM hRp hr hrRp hbd hbb K
    refine ⟨C,H,hC,hH,?_⟩
    intro h hhH
    have he := herror h hhH
    simpa only [G,cb,v,Finset.mul_sum,mul_div_assoc] using he
  have he := finite_complex_coefficients_unique_of_exp_comparison F G ca cb m hpre hpost hcomp m le_rfl
  have hv : v ≠ 0 := by
    dsimp [v]
    exact_mod_cast (Real.sqrt_pos.mpr (show 0 < 2*Real.pi by positivity)).ne'
  exact (mul_left_cancel₀ hv he).symm

end WP.HigherOrder.V5
