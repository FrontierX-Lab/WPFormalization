import Papers.WP.Proof.HigherOrder.V5GaussianCommonConstants

set_option maxHeartbeats 7200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.Analysis.V5
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The original complete Gaussian conclusions are produced on one actual
source model, with common domain, cutoff, real-h native order budget, rate,
constants and threshold. The switching overlap is a separate next theorem. -/
lemma actual_source_gaussian_conclusions (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ),
    ∃ (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (Ctilde Cn Bn cp CR DR cR : ℝ),
      SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
        Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H ∧
      0 < cp ∧ cp < κ/2 ∧ cp ≤ cR*νstar/2 ∧ 2*cp < 1 ∧
      2*cp*Real.log (Real.exp 1/(2*cp)) < a ∧
      GaussianConclusions P p Ω U L S Bc Yc νstar Bfe κ τ a H D Ctilde Cn Bn cp CR DR cR := by
  obtain ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,a,c,cPhase,
    Camp,Cpo,Bpo,C,Hsource,_cU,_hcU,_hmap,hcert,D,Ctilde,Cn0,Bn0,hCoef,hGeo,hSmallτ⟩ :=
    one_joint_source_gaussian_small_cutoff P p hp
  obtain ⟨hν,_hη,hτ,_ha0,ha,_haa0,_hc,_hcPhase,_hC,hHs,hκ,_hκFE,hκB,_hcFE⟩ :=
    source_certificate_positive_scalars P p Ω U L S Bc Yc xν Qν Z Cfe Bfe cFE κ rsrc R ν0 νstar d η τ
      a0 a c cPhase Camp Cpo Bpo C Hsource hcert
  have hfamily := hcert.1
  have hsource := hcert.2.1
  have hBfe : 0 < Bfe := hfamily.2.2.2.1
  have hLa := hfamily.2.2.2.2.1
  obtain ⟨hCt,hCn0,hBn0,hT,hraw,haxis,hAnalytic,hCoefficient⟩ := hCoef
  let Cgeo : ℝ := 2/D.radius
  have hCgeo : 0 < Cgeo := div_pos (by norm_num) D.radius_pos
  have hCut := gaussian_cutoff_control_of_geometry p Ω U S Bc Yc νstar D hGeo τ Cgeo hτ hSmallτ le_rfl
  have hRawBound (s : ℕ) := (hraw s).2
  obtain ⟨CR,DR,cR,hRControl⟩ := actual_poisson_R_control
  have hcR : 0 < cR := hRControl.2.2.1
  obtain ⟨Hb,hHb,hBudget⟩ := gaussian_real_native_budget Bfe κ hBfe hκ hκB
  obtain ⟨Ag,Eg,cg,Hg,hAg,hEg,hcg,hHg,hGaussian⟩ :=
    gaussian_actual_finite_model_remainder p Ω U S Bc Yc νstar D L Ctilde Bfe hCt.le hBfe.le hT hRawBound τ hτ hCut.2.1
  obtain ⟨ct,Ctail,hct,hct16,hCtail,hTail⟩ :=
    gaussian_actual_polynomial_tail_linear_window p Ω U S Bc Yc νstar D L Ctilde Bfe hCt hBfe.le hT hRawBound τ hτ hCut.2.1
  obtain ⟨Cl,Bl,cl,Hl,hCl,hBl,hcl,hHl,hLattice⟩ :=
    gaussian_actual_lattice_error P p hp Ω U L S Bc Yc Cfe Bfe νstar hfamily hsource hν D hGeo
  obtain ⟨Hconn,hHconn,hConnUnit⟩ := gaussian_connector_unit_exponential τ hτ
  let anew : ℝ := min a (τ^2/16)
  have hanew : 0 < anew := lt_min ha (by positivity)
  have hanewa : anew ≤ a := min_le_left _ _
  have hanewτ : anew ≤ τ^2/16 := min_le_right _ _
  have hanewTail : anew ≤ τ^2/8 := hanewτ.trans (by nlinarith only [sq_nonneg τ])
  let cap : ℝ := min cg (min ct (min cl (min (κ/4) (min (cR*νstar/2) (1/4)))))
  have hcap : 0 < cap := lt_min hcg (lt_min hct (lt_min hcl
    (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))))
  obtain ⟨cp,hcp,hcpCap,hEntropy⟩ := gaussian_small_common_order anew cap hanew hcap
  have hcpBounds : cp ≤ cg ∧ cp ≤ ct ∧ cp ≤ cl ∧ cp ≤ κ/4 ∧ cp ≤ cR*νstar/2 ∧ cp ≤ 1/4 := by
    simpa only [cap,le_min_iff] using hcpCap
  obtain ⟨hcpg,hcpt,hcpl,hcpκ,hcpR,hcp4⟩ := hcpBounds
  have hcpκhalf : cp < κ/2 := hcpκ.trans_lt (by linarith only [hκ])
  have hcpκle : cp ≤ κ := hcpκ.trans (by linarith only [hκ])
  have hcpHalf : 2*cp < 1 := by linarith only [hcp4]
  let Base : ℝ := gaussianTaylorRemainderBase D.radius
  have hBase : 1 ≤ Base := gaussian_taylor_remainder_base_ge_one _
  let Cn : ℝ := 1+Cn0+Cgeo+Ag+Ctail+2*Ctilde*Real.sqrt (2*Real.pi)+Cl+Base+4*Ctilde*Cgeo
  let Bn : ℝ := 1+Bn0+Eg+Bfe+Bl
  have hCnBounds : 1 ≤ Cn ∧ Cn0 ≤ Cn ∧ Cgeo ≤ Cn ∧ Ag ≤ Cn ∧ Ctail ≤ Cn ∧
      2*Ctilde*Real.sqrt (2*Real.pi) ≤ Cn ∧ Cl ≤ Cn ∧ Base ≤ Cn ∧ 4*Ctilde*Cgeo ≤ Cn := by
    dsimp only [Cn]
    have hsqrt : 0 ≤ 2*Ctilde*Real.sqrt (2*Real.pi) := by positivity
    have hconn : 0 ≤ 4*Ctilde*Cgeo := by positivity
    constructor <;> repeat' first | constructor | linarith only [hCn0,hCgeo,hAg,hCtail,hsqrt,hCl,hBase,hconn]
  obtain ⟨hCn1,hCn0n,hCgeon,hAgn,hCtailn,hUnusedn,hCln,hBasen,hConnn⟩ := hCnBounds
  have hBnBounds : 1 ≤ Bn ∧ Bn0 ≤ Bn ∧ Eg ≤ Bn ∧ Bfe ≤ Bn ∧ Bl ≤ Bn := by
    dsimp only [Bn]
    constructor <;> repeat' first | constructor | linarith only [hBn0,hEg,hBfe,hBl]
  obtain ⟨hBn1,hBn0n,hEgn,hBfen,hBln⟩ := hBnBounds
  let H : ℝ := Hsource+Hb+Hg+Hl+Hconn+16
  have hHBounds : Hsource ≤ H ∧ Hb ≤ H ∧ Hg ≤ H ∧ Hl ≤ H ∧ Hconn ≤ H ∧ 16 ≤ H := by
    dsimp only [H]
    constructor <;> repeat' first | constructor | linarith only [hHs,hHb,hHg,hHl,hHconn]
  obtain ⟨hHsource,hHbudget,hHgaussian,hHlattice,hHconnector,hH16⟩ := hHBounds
  have hHpos : 1 < H := hHs.trans_le hHsource
  have hHh (h : ℝ) (hhH : H ≤ h) : 0 < h := zero_lt_one.trans (hHpos.trans_le hhH)
  have hBudgetH (h : ℝ) (hhH : H ≤ h) : Bfe*((⌊κ*h⌋₊:ℝ)+1)/h < 1/2 := hBudget h (hHbudget.trans hhH)
  have hBudgetK (h : ℝ) (hhH : H ≤ h) (K : ℕ) (hK : (K:ℝ) ≤ cp*h) : Bfe*((K:ℝ)+1)/h ≤ 1/2 := by
    have hh := hHh h hhH
    have hKJ : K ≤ ⌊κ*h⌋₊ := Nat.le_floor (hK.trans (mul_le_mul_of_nonneg_right hcpκle hh.le))
    apply le_of_lt (lt_of_le_of_lt ?_ (hBudgetH h hhH))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hKJ 1) hBfe.le) hh.le
  have hCertRate := source_certificate_decrease_rate P p Ω U L S Bc Yc xν Qν Z Cfe Bfe cFE κ rsrc R ν0 νstar d η τ
    a0 a c cPhase Camp Cpo Bpo C Hsource anew hcert hanew hanewa
  have hCertNew := source_certificate_enlarge_threshold P p Ω U L S Bc Yc xν Qν Z Cfe Bfe cFE κ rsrc R ν0 νstar d η τ
    a0 anew c cPhase Camp Cpo Bpo C Hsource H hCertRate hHsource
  have hCoefNew := gaussian_coefficient_control_enlarge L D Bfe Ctilde Cn0 Bn0 Cn Bn
    ⟨hCt,hCn0,hBn0,hT,hraw,haxis,hAnalytic,hCoefficient⟩ hCn0n hBn0n
  have hCutNew := gaussian_cutoff_control_enlarge D τ Cgeo Cn hCut hCgeon
  refine ⟨Ω,U,L,S,Bc,Yc,xν,Qν,Z,Cfe,Bfe,cFE,κ,rsrc,R,ν0,νstar,d,η,τ,a0,anew,c,cPhase,Camp,Cpo,Bpo,C,H,
    D,Ctilde,Cn,Bn,cp,CR,DR,cR,hCertNew,hcp,hcpκhalf,hcpR,hcpHalf,hEntropy,?_⟩
  refine ⟨hCt,hCn1,hBn1,hcp,hCut.2.1,hRControl,hBudgetH,hT,hraw,haxis,hAnalytic,hCoefNew.2.2.2.2.2.2.2, hCutNew.2.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro Y hY h _hh J
    exact gaussian_actual_finite_integrability p Ω U S Bc Yc νstar D L hLa hT τ Cgeo hCut Y hY h J
  · intro Y hY h hhH
    let J : ℕ := ⌊κ*h⌋₊
    have hh := hHh h hhH
    have hbound := gaussian_actual_connector_bound p Ω U S Bc Yc νstar D L hLa hT τ Cgeo Ctilde Bfe hCut
      hCgeo.le hCt.le hBfe.le hRawBound Y hY h hh J (hBudgetH h hhH).le
    refine ⟨gaussian_exact_contour_deformation p Ω U S Bc Yc νstar D L hLa hT τ Cgeo hCut Y hY h J,
      hbound.trans ?_,?_⟩
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hConnn (Real.sqrt_nonneg h)) (sq_nonneg τ)) (Real.exp_pos _).le
    · have hu := hConnUnit h (hHconnector.trans hhH)
      have he : Real.exp (-(τ^2/16)*h) ≤ Real.exp (-anew*h) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hanewτ hh.le])
      calc _ = Cn*(Real.sqrt h*τ^2*Real.exp (-h*τ^2/4)) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (hu.trans he) (zero_le_one.trans hCn1)
  · intro Y hY h hhH K s hs _hK
    let m : ℕ := K-s+1
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hτr2 : τ ≤ D.radius/2 := hSmallτ.trans (by linarith only [D.radius_pos])
    have ht := gaussian_actual_raw_taylor_remainder p Ω U S Bc Yc νstar D L hT s (hraw s).1 Y hY τ h hτ hτr2 (hHh h hhH) m hm
    apply ht.trans
    apply mul_le_mul' ?_ le_rfl
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hBase) hBasen m) (Nat.cast_nonneg _))
      (pow_nonneg (hHh h hhH).le m)
  · intro Y _hY h hh s m
    exact gaussian_actual_polynomial_moments (fun w => gaussianTransformedAmplitude L D s (Y,w)) h hh m
  · intro Y hY h hhH K hK
    have hh := hHh h hhH
    have ht := hTail Y hY h (hH16.trans hhH) K
      (hK.trans (mul_le_mul_of_nonneg_right hcpt hh.le)) (hBudgetK h hhH K hK)
    exact ht.trans (mul_le_mul hCtailn
      (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hanewTail hh.le]))
      (Real.exp_pos _).le (zero_le_one.trans hCn1))
  · intro Y hY h hhH K _hK hKJ
    exact (gaussian_actual_unused_amplitudes p Ω U S Bc Yc νstar D L Ctilde Bfe hCt.le hBfe.le hT hRawBound
      τ hτ hCut.2.1 Y hY h (hHh h hhH) ⌊κ*h⌋₊ K hKJ.le (hBudgetH h hhH).le).trans
      (gaussian_factorial_majorant_mono _ _ Cn Bn h (K+1) hBfe.le (zero_le_one.trans hCn1) hUnusedn hBfen (hHh h hhH))
  · intro Y hY h hhH K hK hKJ
    have hh := hHh h hhH
    have hm := hGaussian Y hY h (hHgaussian.trans hhH) ⌊κ*h⌋₊ K hKJ.le (hBudgetH h hhH).le
      (hK.trans (mul_le_mul_of_nonneg_right hcpg hh.le))
    have hm' := hm.trans (gaussian_factorial_majorant_mono Ag Eg Cn Bn h (K+1) hEg.le (zero_le_one.trans hCn1) hAgn hEgn hh)
    have hc := gaussian_actual_connector_bound p Ω U S Bc Yc νstar D L hLa hT τ Cgeo Ctilde Bfe hCut
      hCgeo.le hCt.le hBfe.le hRawBound Y hY h hh ⌊κ*h⌋₊ (hBudgetH h hhH).le
    have hcx : ‖premorseIntegral L D h τ ⌊κ*h⌋₊ Y-gaussianIntegral L D h τ ⌊κ*h⌋₊ Y‖ ≤ Cn*Real.exp (-anew*h) := by
      apply hc.trans
      have hu := hConnUnit h (hHconnector.trans hhH)
      have he := Real.exp_le_exp.mpr (show -(τ^2/16)*h ≤ -anew*h by nlinarith only [mul_le_mul_of_nonneg_right hanewτ hh.le])
      calc _ = (4*Ctilde*Cgeo)*(Real.sqrt h*τ^2*Real.exp (-h*τ^2/4)) := by ring
           _ ≤ (4*Ctilde*Cgeo)*Real.exp (-anew*h) := mul_le_mul_of_nonneg_left (hu.trans he) (by positivity)
           _ ≤ _ := mul_le_mul_of_nonneg_right hConnn (Real.exp_pos _).le
    exact (norm_sub_le_norm_sub_add_norm_sub _ (gaussianIntegral L D h τ ⌊κ*h⌋₊ Y) _).trans
      ((add_le_add hcx hm').trans_eq (add_comm _ _))
  · intro s m Y hY
    exact gaussian_actual_fixed_CG2 P p Ω U L S Bc Yc Cfe Bfe νstar hfamily hsource hν D hGeo s m Y hY
  · intro n Y hY
    exact ⟨gaussian_actual_numerator_physical P p hp Ω U L S Bc Yc Cfe Bfe νstar hfamily hsource hν D hGeo Y hY n,
      gaussian_actual_extracted_physical P p hp Ω U L S Bc Yc Cfe Bfe νstar hfamily hsource hν D hGeo Y hY n⟩
  · intro s K Y hY
    exact gaussian_actual_single_premorse_asymptotic P p Ω U L S Bc Yc Cfe Bfe νstar hfamily hsource hν D hGeo
      Ctilde τ Cgeo hCt hCgeo.le hT hRawBound hCut s K Y hY
  · intro n
    exact gaussian_actual_extracted_critical P p hp Ω U L S Bc Yc Cfe Bfe νstar hfamily hsource hν D hGeo hT n
  · intro g k hs hg hk
    dsimp only
    intro hratio
    have hh := hHh (complexity g p:ℝ) hg
    have hY := gaussian_actual_lattice_segment g p k νstar hν hh hratio
    refine ⟨gaussian_actual_lattice_central_integral p g k hs hk Ω U L S Bc Yc νstar κ τ hsource D hτ hCut.2.1 hY,
      gaussian_actual_extractionQ_normalization g p k hs hp hk,?_⟩
    intro K hK
    have he := hLattice g k hs (hHlattice.trans hg) hratio K
      (hK.trans (mul_le_mul_of_nonneg_right hcpl hh.le))
    apply he.trans
    exact (gaussian_factorial_majorant_mono Cl Bl Cn Bn (complexity g p:ℝ) (K+1) hBl.le
      (zero_le_one.trans hCn1) hCln hBln hh).trans (le_add_of_nonneg_right (by positivity))

end WP.HigherOrder.V5
