import Papers.WP.Proof.HigherOrder.V5GaussianSingleSourceFamily

set_option maxHeartbeats 6000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory Asymptotics WP.Analysis WP.Analysis.V5
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_actual_single_premorse_asymptotic (P : PsiTheory) (p : ℕ)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Cfe Bfe ν : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (hν : 0 < ν)
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (hgeo : GaussianGeometricControl D)
    (Ctilde τ Cgeo : ℝ) (hCtilde : 0 < Ctilde) (hCgeo : 0 ≤ Cgeo)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)))
    (hraw : ∀ s, rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (Ctilde*Bfe^s*(s.factorial:ℝ)))
    (hcut : GaussianCutoffControl D τ Cgeo)
    (s K : ℕ) (Y : ℝ) (hY : Y ∈ Ico (densityY ν) y₀) :
    (fun h : ℝ => singlePremorseIntegral L D h τ s Y-
      (1/Real.sqrt (2*Real.pi):ℂ)*∑ m ∈ Finset.range (K+1),
        (fixedAmplitudeCG2Coefficient P p s m (XR Y):ℂ)/(h:ℂ)^m)
      =O[atTop] (fun h : ℝ => (h:ℂ)⁻¹^(K+1)) := by
  let Lsingle : ℕ → ℂ → ℂ := gaussianSingleSourceFamily L s
  let M : ℝ := Ctilde*Bfe^s*(s.factorial:ℝ)+1
  have hBfe : 0 < Bfe := hfamily.2.2.2.1
  have hM : 0 < M := by dsimp [M]; positivity
  have hrawM : rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal M :=
    (hraw s).trans (ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith only))
  have hrawSingle := gaussian_single_source_raw_bound p Ω U S Bc Yc ν D L s M hrawM
  obtain ⟨hLsingle,hTsingle⟩ := gaussian_single_source_analytic p Ω U S Bc Yc ν D L
    hfamily.2.2.2.2.1 hT s
  obtain ⟨A,E,cp,H,hA,hE,hcp,_hH,hmodel⟩ := gaussian_actual_finite_model_remainder p Ω U S Bc Yc ν D
    Lsingle M 1 hM.le zero_le_one hTsingle hrawSingle τ hcut.1 hcut.2.1
  have hYD : (Y:ℂ) ∈ D.domain := D.covers_segment Y ⟨hY.1,hY.2.le⟩
  let Hnew : ℝ := max H (max 1 (max (2*((K:ℝ)+1)) ((K:ℝ)/cp)))
  let b : ℝ := τ^2/4
  let T : ℝ := (4*M*Cgeo*τ^2)*((2/b)*(2/b)^(K+1)*((K+1).factorial:ℝ))
  let C : ℝ := T+A*E^(K+1)*((K+1).factorial:ℝ)
  have hb : 0 < b := by dsimp [b]; have hτ := hcut.1; positivity
  have hTnonneg : 0 ≤ T := by dsimp [T]; positivity
  have hnum (n : ℕ) : gaussianNumeratorCoefficient Lsingle D n Y=
      (fixedAmplitudeCG2Coefficient P p s n (XR Y):ℂ) :=
    (gaussian_single_source_numerator p Ω U S Bc Yc ν D L s n Y).trans
      (gaussian_actual_fixed_CG2 P p Ω U L S Bc Yc Cfe Bfe ν hfamily hsource hν D hgeo s n Y hY)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop Hnew] with h hhH
  have hhModel : H ≤ h := (le_max_left _ _).trans hhH
  have hh1 : 1 ≤ h := (le_max_left _ _).trans ((le_max_right _ _).trans hhH)
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hhWin : 2*((K:ℝ)+1) ≤ h :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hhH))
  have hhK : (K:ℝ)/cp ≤ h :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hhH))
  have hKcp : (K:ℝ) ≤ cp*h := by
    have he := (div_le_iff₀ hcp).mp hhK
    simpa only [mul_comm] using he
  have hwindow : 1*((K:ℝ)+1)/h ≤ 1/2 := (div_le_iff₀ hh).mpr (by linarith only [hhWin])
  have hm := hmodel Y hYD h hhModel K K le_rfl hwindow hKcp
  simp_rw [hnum] at hm
  have hc := gaussian_actual_connector_bound p Ω U S Bc Yc ν D Lsingle hLsingle hTsingle τ Cgeo M 1 hcut
    hCgeo hM.le zero_le_one hrawSingle Y hYD h hh K hwindow
  rw [gaussian_single_source_premorse_integral] at hc
  have hx := normalized_outer_exp_factorial_bound (1/2) b h (by norm_num) hb hh1 (K+1)
  rw [←Real.sqrt_eq_rpow] at hx
  have hconn : ‖singlePremorseIntegral L D h τ s Y-gaussianIntegral Lsingle D h τ K Y‖ ≤ T/h^(K+1) := by
    apply hc.trans
    calc _ = (4*M*Cgeo*τ^2)*(Real.sqrt h*Real.exp (-(b*h))) := by dsimp [b]; ring
         _ ≤ (4*M*Cgeo*τ^2)*((2/b)*(2/b)^(K+1)*((K+1).factorial:ℝ)/h^(K+1)) :=
           mul_le_mul_of_nonneg_left hx (by positivity)
         _ = _ := by dsimp [T]; ring
  have herr : ‖singlePremorseIntegral L D h τ s Y-
      (1/Real.sqrt (2*Real.pi):ℂ)*∑ m ∈ Finset.range (K+1),
        (fixedAmplitudeCG2Coefficient P p s m (XR Y):ℂ)/(h:ℂ)^m‖ ≤ C/h^(K+1) := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ (gaussianIntegral Lsingle D h τ K Y) _).trans
      ((add_le_add hconn hm).trans_eq (by dsimp [C]; ring))
  have hn : ‖(h:ℂ)⁻¹^(K+1)‖=h⁻¹^(K+1) := by
    simp only [norm_pow,norm_inv,Complex.norm_of_nonneg hh.le]
  rw [hn]
  simpa only [div_eq_mul_inv,inv_pow] using herr

end WP.HigherOrder.V5
