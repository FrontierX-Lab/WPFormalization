import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCuspRemovalRate
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCampbellNormalization
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingCountProbability

/-! Quantitative original physical-window Campbell moments for Appendix K.5. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Critical.DisjointPants

open WP WP.External WP.RandomGeometry WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.ActualMovingTests
open WP.V5.Spectral.HeckeTailMomentProof WP.V5.Spectral.HeckeProfileProof
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount
open Filter Real Set MeasureTheory Asymptotics
open scoped BigOperators ENNReal _root_.Topology

universe u v w z

private theorem growing_boundary_error_genus_power (r : ℕ) (C ρ : ℝ)
    (hC : 0 ≤ C) (hρ : ρ<1/2) :
    ∀ᶠ g : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ sqrt (g:ℝ) →
      ∀ S∈Icc (0:ℝ) (log (g:ℝ)),
      C*((((n-r:ℕ):ℝ)+1)/g)*(1+r*S)^(r+2) ≤ 2*C*(g:ℝ)^(-ρ) := by
  let q : ℝ := ((1/2:ℝ)-ρ)/(r+2)
  have hq : 0<q := div_pos (sub_pos.mpr hρ) (by positivity)
  have hG : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun g : ℕ => (1+(r:ℝ)*log (g:ℝ))/(g:ℝ)^q) atTop (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hq).comp hG)
    have h2 := ((isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero.comp hG).const_mul (r:ℝ)
    simpa only [Function.comp_apply,←one_div,mul_zero,zero_add,add_div,mul_div_assoc] using h1.add h2
  filter_upwards [eventually_ge_atTop (1:ℕ),
    hA.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with g hg hA
  intro n hN S hS
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hg₀ : 0<(g:ℝ) := zero_lt_one.trans_le hg₁
  have hRoot : 1 ≤ sqrt (g:ℝ) := one_le_sqrt.mpr hg₁
  have hNS : ((n-r:ℕ):ℝ) ≤ sqrt (g:ℝ) := (by exact_mod_cast Nat.sub_le n r : ((n-r:ℕ):ℝ) ≤ n).trans hN
  have hFrac : (((n-r:ℕ):ℝ)+1)/g ≤ 2/sqrt (g:ℝ) := by
    calc
      _ ≤ (2*sqrt (g:ℝ))/g := div_le_div_of_nonneg_right (by linarith only [hNS,hRoot]) hg₀.le
      _ = (2*sqrt (g:ℝ))/(sqrt (g:ℝ))^2 := by rw [sq_sqrt hg₀.le]
      _ = _ := by field_simp [(sqrt_pos.mpr hg₀).ne']
  have hRS : 0 ≤ 1+(r:ℝ)*S := by have := hS.1; positivity
  have hBase : 1+(r:ℝ)*S ≤ (g:ℝ)^q := by
    calc
      _ ≤ 1+(r:ℝ)*log (g:ℝ) := by gcongr; exact hS.2
      _ ≤ _ := by simpa only [one_mul] using (div_le_iff₀ (rpow_pos_of_pos hg₀ q)).mp hA.le
  have hLogPow : (1+(r:ℝ)*S)^(r+2) ≤ (g:ℝ)^((1/2:ℝ)-ρ) := by
    calc
      _ ≤ ((g:ℝ)^q)^(r+2) := pow_le_pow_left₀ hRS hBase _
      _ = (g:ℝ)^(q*((r+2:ℕ):ℝ)) := (rpow_mul_natCast hg₀.le _ _).symm
      _ = _ := by
        congr 1
        dsimp only [q]
        push_cast
        field_simp
  calc
    _ ≤ (C*(2/sqrt (g:ℝ)))*(g:ℝ)^((1/2:ℝ)-ρ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hFrac hC) hLogPow (by positivity) (by positivity)
    _ = (2*C)*((g:ℝ)^((1/2:ℝ)-ρ)/(g:ℝ)^(1/2:ℝ)) := by rw [sqrt_eq_rpow]; ring
    _ = _ := by rw [← rpow_sub hg₀]; congr 2; ring

/-- Original ordered disjoint physical WP Campbell counts at every
threshold c²<t<1/4 have the exact finite-label leading term and a uniform
relative O(g^(-ρ)) error, for any fixed 0<ρ<1/2. -/
theorem moving_edge_physical_campbell_uniform {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0<cuspScale g (n g))
    (hLog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (r : ℕ) (hr : 0<r) (ρ : ℝ) (hρ₀ : 0<ρ) (hρ : ρ<1/2) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ g : ℕ in atTop,
      ∀ t∈Ico ((cuspScale g (n g))^2) (1/4:ℝ),
      let S := edgeWaistCutoff t 1
      let Z (X : G.Moduli g (n g) (fun _=>0)) :=
        (windowCount T X S (fun _ : Fin r => Icc (0:ℝ) S):ℝ)
      let B := ((n g).descFactorial (2*r):ℝ)/(8*Real.pi^2*g)^r*(edgeProfileTailLength t)^r
      Integrable Z (wpProbability G g (n g)) ∧
        |(∫ X,Z X ∂wpProbability G g (n g))-B| ≤ D*(g:ℝ)^(-ρ)*B := by
  obtain ⟨A,hA,hG,hVolume⟩ := moving_edge_wp_cusp_removal_error G r
  obtain ⟨C,hC,G₀,hCampbell⟩ := moving_edge_campbell_growing_rectangle T MI r
  let c g := cuspScale g (n g)
  let U g := edgeWaistCutoff 1 (c g)
  have hULog := moving_waist_cutoff_le_log_eventually n hc hPos hLog 1 one_pos
  have hCsmall : ∀ᶠ g : ℕ in atTop, (c g)^2<1/4 := by
    have h := hc.pow 2
    rw [zero_pow (by decide : (2:ℕ)≠0)] at h
    exact h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))
  have hN := weak_moving_cusps_tendsto n hPos hLog
  have hDecay : Tendsto (fun g : ℕ => (g:ℝ)^(-ρ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hρ₀).comp tendsto_natCast_atTop_atTop
  refine ⟨A+2*C*(1+A),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (max hG G₀)),
    hPos,hCsmall,hULog,hN.eventually_ge_atTop (2*r),
    hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    hDecay.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    growing_boundary_error_genus_power r C ρ hC.le hρ]
    with g hg hc₀ hcs hUL hNg hc1 hDec hErr
  intro t ht
  dsimp only
  let S := edgeWaistCutoff t 1
  let μ := wpProbability G g (n g)
  let Z (X : G.Moduli g (n g) (fun _=>0)) := windowCount T X S (fun _ : Fin r => Icc (0:ℝ) S)
  let B := ((n g).descFactorial (2*r):ℝ)/(8*Real.pi^2*g)^r*(edgeProfileTailLength t)^r
  let R := (8*Real.pi^2*g)^r*cuspVolume G g (n g-r)/cuspVolume G g (n g)
  let e := C*((((n g-r:ℕ):ℝ)+1)/g)*(1+r*S)^(r+2)
  let δ := (g:ℝ)^(-ρ)
  have hg₂ : 2 ≤ g := (le_max_left _ _).trans hg
  have hg₁ : 1 ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
  have hg₀ : 0<(g:ℝ) := zero_lt_one.trans_le hg₁
  have hRoot : 0<sqrt (g:ℝ) := sqrt_pos.mpr hg₀
  have hnRoot : (n g:ℝ) ≤ sqrt (g:ℝ) := by
    have h := (div_lt_iff₀ hRoot).mp hc1
    simpa only [one_mul] using h.le
  have hNmark : ((n g-r:ℕ):ℝ) ≤ sqrt (g:ℝ) :=
    (by exact_mod_cast Nat.sub_le (n g) r : ((n g-r:ℕ):ℝ) ≤ n g).trans hnRoot
  have ht₀ : 0<t := (sq_pos_of_pos hc₀).trans_le ht.1
  obtain ⟨hS,hJ⟩ := moving_edge_physical_sinh_prefix_eq t ht₀ ht.2
  have hSval : waistProfile S=t := by
    simpa only [S,one_pow,mul_one] using (actual_waist_threshold_exact t 1 ht₀ one_pos
      (by simpa only [one_pow,mul_one] using ht.2)).2
  have hUData := actual_waist_threshold_exact 1 (c g) one_pos hc₀ (by simpa only [one_mul] using hcs)
  have hSU : S ≤ U g := by
    by_contra! h
    have hAnti := waistProfile_strictAntiOn hUData.1.le hS.le h
    rw [hSval,hUData.2,one_mul] at hAnti
    exact (not_lt_of_ge ht.1) hAnti
  have hSLog : S ≤ log (g:ℝ) := hSU.trans hUL
  have he₀ : 0 ≤ e := by dsimp only [e]; positivity
  have he : e ≤ 2*C*δ := hErr (n g) hnRoot S ⟨hS.le,hSLog⟩
  have hRaw := hVolume g (by omega) (n g) (by omega) hnRoot
  have hR : |R-1| ≤ A*δ := by
    refine hRaw.trans ?_
    rw [div_eq_mul_inv,sqrt_eq_rpow,←rpow_neg hg₀.le]
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply rpow_le_rpow_of_exponent_le hg₁
    linarith
  have hRAbs : |R| ≤ 1+A := by
    have hAbs := abs_add_le (R-1) 1
    rw [sub_add_cancel,abs_one] at hAbs
    have hAδ := mul_le_mul_of_nonneg_left (show δ ≤ 1 from hDec.le) hA.le
    linarith only [hR,hAbs,hAδ]
  have hδ₀ : 0 ≤ δ := rpow_nonneg hg₀.le _
  have hB : 0 ≤ B := by
    dsimp only [B]
    have : 0 ≤ edgeProfileTailLength t := ENNReal.toReal_nonneg
    positivity
  have hR₀ : 0 ≤ R := by
    dsimp only [R]
    have hV (k : ℕ) : 0<cuspVolume G g k := by
      rw [Geometry.cuspVolume_eq_volumeModel P G _ _ (by unfold Stable; omega)]
      exact volume_pos P g k hg₂
    exact div_nonneg (mul_nonneg (by positivity) (hV _).le) (hV _).le
  have hREq :
      (((n g).descFactorial (2*r):ℝ)/((2:ℝ)^r*cuspVolume G g (n g))) *
        cuspVolume G g (n g-r) *
        (∏ _ : Fin r, ∫ s in Icc (0:ℝ) S, 2*Real.sinh (s/2)) = R*B := by
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,hJ,mul_pow]
    dsimp only [R,B]
    field_simp [Real.pi_ne_zero,hg₀.ne']
  obtain ⟨hLow,hHigh⟩ := hCampbell g (n g) (by omega) hNg hNmark S hS.le
    (fun _ => Icc (0:ℝ) S) (fun _ => measurableSet_Icc) (fun _ => Subset.rfl)
  rw [hREq] at hLow hHigh
  let N (X : G.Moduli g (n g) (fun _=>0)) := (Z X:ℝ≥0∞)
  let m := ∫⁻ X,N X ∂μ
  have hm : m<⊤ := hHigh.trans_lt ENNReal.ofReal_lt_top
  have hNmeas : Measurable N := windowCount_measurable T MI (by omega) hr S
    (fun _ => Icc (0:ℝ) S) (fun _ => measurableSet_Icc) (fun _ => Subset.rfl)
  have hNfin : ∀ᵐ X ∂μ, N X≠⊤ := Eventually.of_forall fun X => ENNReal.natCast_ne_top (Z X)
  have hI : Integrable (fun X => (Z X:ℝ)) μ := by
    simpa only [N,ENNReal.toReal_natCast] using (integrable_toReal_iff hNmeas.aemeasurable hNfin).mpr hm.ne
  have hReal : m.toReal=∫ X,(Z X:ℝ) ∂μ := by
    simpa only [N,ENNReal.toReal_natCast] using (integral_toReal hNmeas.aemeasurable (hNfin.mono fun _ h => lt_top_iff_ne_top.mpr h)).symm
  have hLb : (1-e)*(R*B) ≤ m.toReal := by
    by_cases h₀ : 0 ≤ (1-e)*(R*B)
    · have h := ENNReal.toReal_mono hm.ne hLow
      rwa [ENNReal.toReal_ofReal h₀] at h
    · exact (le_of_not_ge h₀).trans ENNReal.toReal_nonneg
  have hUb : m.toReal ≤ (1+e)*(R*B) := by
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hHigh).trans_eq
    exact ENNReal.toReal_ofReal (by positivity)
  let D := A+2*C*(1+A)
  have hE (a : ℝ) (ha : |a| ≤ e) : |(1+a)*R-1| ≤ D*δ := by
    rw [show (1+a)*R-1=(R-1)+a*R by ring]
    calc
      _ ≤ |R-1|+|a*R| := abs_add_le _ _
      _ = |R-1|+|a| * |R| := by rw [abs_mul]
      _ ≤ A*δ+(2*C*δ)*(1+A) :=
        add_le_add hR (mul_le_mul (ha.trans he) hRAbs (abs_nonneg _) (by positivity))
      _ = _ := by dsimp only [D]; ring
  have hL := mul_le_mul_of_nonneg_right (abs_le.mp (hE (-e) (by simp [abs_of_nonneg he₀]))).1 hB
  have hU := mul_le_mul_of_nonneg_right (abs_le.mp (hE e (by simp [abs_of_nonneg he₀]))).2 hB
  refine ⟨hI,?_⟩
  rw [←hReal]
  exact abs_le.mpr ⟨by nlinarith only [hL,hLb],by nlinarith only [hU,hUb]⟩

/-- The original full physical first expectation and ordered disjoint pair
bound used in (K.27), uniformly throughout the whole original threshold
window. This does not yet use any expected geometric discard estimate. -/
theorem moving_edge_full_physical_first_pair_bounds {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0<cuspScale g (n g))
    (hLog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (ρ : ℝ) (hρ₀ : 0<ρ) (hρ : ρ<1/2) :
    ∃ A Cpair : ℝ, 0<A ∧ 0<Cpair ∧ ∀ᶠ g : ℕ in atTop,
      ∀ t∈Ico ((cuspScale g (n g))^2) (1/4:ℝ),
      let μ := wpProbability G g (n g)
      let Z (X : G.Moduli g (n g) (fun _=>0)) := (pantsEnergyCount H X (1/4-t):ℝ)
      let S := edgeWaistCutoff t 1
      let Q (X : G.Moduli g (n g) (fun _=>0)) :=
        (windowCount T X S (fun _ : Fin 2 => Icc (0:ℝ) S):ℝ)
      let B := ((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*edgeProfileTailLength t
      Integrable Z μ ∧ |(∫ X,Z X ∂μ)-B| ≤ A*(g:ℝ)^(-ρ)*B ∧
        Integrable Q μ ∧ (∫ X,Q X ∂μ) ≤ Cpair*(cuspScale g (n g))^4/t^2 := by
  obtain ⟨A,hA,hF⟩ := moving_edge_physical_campbell_uniform T MI n hc hPos hLog 1 one_pos ρ hρ₀ hρ
  obtain ⟨D,hD,hP⟩ := moving_edge_physical_campbell_uniform T MI n hc hPos hLog 2 (by norm_num) ρ hρ₀ hρ
  obtain ⟨C,hC,hMajor⟩ := actual_edge_profile_majorant
  have hκ : 0<edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  let Cpair := (1+D)*edgeIntensityConstant^2*C^2
  have hCpair : 0<Cpair := by dsimp only [Cpair]; positivity
  have hN := weak_moving_cusps_tendsto n hPos hLog
  have hDecay : Tendsto (fun g : ℕ => (g:ℝ)^(-ρ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hρ₀).comp tendsto_natCast_atTop_atTop
  refine ⟨A,Cpair,hA,hCpair,?_⟩
  filter_upwards [hF,hP,hPos,eventually_ge_atTop (2:ℕ),hN.eventually_ge_atTop 2,
    hDecay.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with g hF hP hgC hg hn hDec
  intro t ht
  dsimp only
  let c := cuspScale g (n g)
  let S := edgeWaistCutoff t 1
  let μ := wpProbability G g (n g)
  let Q (X : G.Moduli g (n g) (fun _=>0)) := (windowCount T X S (fun _ : Fin 2 => Icc (0:ℝ) S):ℝ)
  let B := ((n g:ℝ)*(n g-1)/g)*edgeIntensityConstant*edgeProfileTailLength t
  let B₂ := ((n g).descFactorial 4:ℝ)/(8*Real.pi^2*g)^2*(edgeProfileTailLength t)^2
  have ht₀ : 0<t := (sq_pos_of_pos hgC).trans_le ht.1
  have hT : t*(1:ℝ)^2<1/4 := by simpa only [one_pow,mul_one] using ht.2
  have hZ (X : G.Moduli g (n g) (fun _=>0)) :
      windowCount T X S (fun _ : Fin 1 => Icc (0:ℝ) S)=pantsEnergyCount H X (1/4-t) := by
    simpa only [S,one_pow,mul_one] using (moving_edge_one_window_eq_model_count T X ht₀ one_pos hT)
  have hFactor : ((n g).descFactorial 2:ℝ)=(n g:ℝ)*(n g-1) := by
    rw [show (2:ℕ)=1+1 by decide,Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,
      Nat.cast_sub (by omega : 1≤n g),Nat.cast_one,mul_comm]
  have hRef : ((n g).descFactorial 2:ℝ)/(8*Real.pi^2*g)^1*(edgeProfileTailLength t)^1=B := by
    rw [hFactor,pow_one,pow_one]
    dsimp only [B,edgeIntensityConstant]
    field_simp
  obtain ⟨hI,hFirst⟩ := hF t ht
  have hI' : Integrable (fun X => (pantsEnergyCount H X (1/4-t):ℝ)) μ := by
    simpa only [← hZ] using hI
  have hFirst' : |(∫ X,(pantsEnergyCount H X (1/4-t):ℝ) ∂μ)-B| ≤ A*(g:ℝ)^(-ρ)*B := by
    simpa only [show 2*1=2 by decide,←hZ,hRef] using hFirst
  obtain ⟨hQ,hSecond⟩ := hP t ht
  refine ⟨hI',hFirst',hQ,?_⟩
  have hg₀ : 0<(g:ℝ) := Nat.cast_pos.mpr (by omega)
  have hB₂ : 0≤B₂ := by dsimp only [B₂]; positivity
  have hSecond' : (∫ X,Q X ∂μ)-B₂ ≤ D*(g:ℝ)^(-ρ)*B₂ :=
    (abs_le.mp hSecond).2
  have hSecond'' : (∫ X,Q X ∂μ) ≤ (1+D)*B₂ := by
    have h := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD.le hDec.le) hB₂
    linarith only [h,hSecond']
  obtain ⟨hHt,hProf,_,_⟩ := actual_edge_tail_exact t ht₀ ht.2
  have hLt : edgeProfileTailLength t≤C/t := by
    apply (le_div_iff₀ ht₀).mpr
    have hDen : 0<1+edgeProfileTailLength t := by positivity
    have hLt := hMajor (edgeProfileTailLength t) hHt.le
    rw [hProf] at hLt
    have h := (le_div_iff₀ hDen).mp hLt
    linarith only [h,ht₀]
  have hN₄ : ((n g).descFactorial 4:ℝ)≤(n g:ℝ)^4 := by exact_mod_cast Nat.descFactorial_le_pow (n g) 4
  have hCoef : (n g:ℝ)^4/(8*Real.pi^2*g)^2=edgeIntensityConstant^2*c^4 := by
    have hSqrt : (Real.sqrt (g:ℝ))^4=(g:ℝ)^2 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hg₀.le]
    dsimp only [c,cuspScale,edgeIntensityConstant]
    rw [div_pow,hSqrt]
    field_simp [hg₀.ne',Real.pi_ne_zero]
  have hBupper : B₂≤edgeIntensityConstant^2*c^4*(C/t)^2 := by
    calc
      _ ≤ ((n g:ℝ)^4/(8*Real.pi^2*g)^2)*(edgeProfileTailLength t)^2 := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN₄ (by positivity)) (sq_nonneg _)
      _ ≤ _ := by
        rw [hCoef]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHt.le hLt _) (by positivity)
  calc
    _ ≤ (1+D)*B₂ := hSecond''
    _ ≤ (1+D)*(edgeIntensityConstant^2*c^4*(C/t)^2) :=
      mul_le_mul_of_nonneg_left hBupper (by positivity)
    _ = _ := by dsimp only [Cpair,c]; ring

end WP.V5.Critical.DisjointPants
