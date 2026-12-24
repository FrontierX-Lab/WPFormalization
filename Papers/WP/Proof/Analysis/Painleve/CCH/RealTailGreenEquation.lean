import Papers.WP.Proof.Analysis.Painleve.CCH.NativeStableAmplitude

/-! Robin Green representation for ordinary real-tail complex two-jets.
Neither a NativeSmall hypothesis nor a canonical background appears in the API. -/
noncomputable section
namespace WP.Analysis.RealTailStable
open MeasureTheory Set Filter PainleveNativeStable
open scoped Topology

def realAmplitude (q p : ℝ → ℂ) (i : Fin 2) (t : ℝ) : ℂ :=
  if i = 0 then Complex.exp (t : ℂ) * (q t - p t) / 2
  else Complex.exp (-(t : ℂ)) * (q t + p t) / 2

def realKernel (q v : ℝ → ℂ) (i : Fin 2) (t : ℝ) : ℂ :=
  if i = 0 then -(Complex.exp (t : ℂ) * v t * q t) / 2
  else Complex.exp (-(t : ℂ)) * v t * q t / 2

lemma realAmplitude_hasDerivAt (q p v : ℝ → ℂ) (t : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (q t + v t * q t) t) (i : Fin 2) :
    HasDerivAt (realAmplitude q p i) (realKernel q v i t) t := by
  have he : HasDerivAt (fun u : ℝ => Complex.exp (u : ℂ)) (Complex.exp (t : ℂ)) t := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (t : ℂ)).cexp).comp_ofReal
  have hm : HasDerivAt (fun u : ℝ => Complex.exp (-(u : ℂ)))
      (-Complex.exp (-(t : ℂ))) t := by
    simpa only [id_eq,mul_neg,mul_one,Pi.neg_apply] using
      (((hasDerivAt_id (t : ℂ)).neg).cexp).comp_ofReal
  fin_cases i
  · change HasDerivAt (fun u : ℝ => Complex.exp (u : ℂ) * (q u - p u) / 2)
      (-(Complex.exp (t : ℂ) * v t * q t) / 2) t
    convert (he.mul (hq.sub hp)).div_const 2 using 1
    dsimp only [Pi.sub_apply]
    ring
  · change HasDerivAt (fun u : ℝ => Complex.exp (-(u : ℂ)) * (q u + p u) / 2)
      (Complex.exp (-(t : ℂ)) * v t * q t / 2) t
    convert (hm.mul (hq.add hp)).div_const 2 using 1
    dsimp only [Pi.add_apply]
    ring

lemma realKernel_continuousOn (q v : ℝ → ℂ) {T : ℝ}
    (hv : ContinuousOn v (Ici T)) (hq : ContinuousOn q (Ici T)) (i : Fin 2) :
    ContinuousOn (realKernel q v i) (Ici T) := by
  have he : Continuous (fun t : ℝ => Complex.exp (t : ℂ)) := by fun_prop
  have hm : Continuous (fun t : ℝ => Complex.exp (-(t : ℂ))) := by fun_prop
  fin_cases i
  · exact (((he.continuousOn.mul hv).mul hq).neg).div_const 2
  · exact ((hm.continuousOn.mul hv).mul hq).div_const 2

lemma realAmplitude_growing_zero (q p : ℝ → ℂ) {C T : ℝ}
    (hb : ∀ t : ℝ, T ≤ t → ‖q t‖ ≤ C ∧ ‖p t‖ ≤ C) :
    Tendsto (realAmplitude q p 1) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun t : ℝ => C * Real.exp (-t))
  · filter_upwards [eventually_ge_atTop T] with t ht
    change ‖Complex.exp (-(t : ℂ)) * (q t + p t) / 2‖ ≤ _
    rw [norm_div,norm_mul,Complex.norm_ofNat]
    have he : ‖Complex.exp (-(t : ℂ))‖ = Real.exp (-t) := by
      simpa only [Complex.ofReal_neg] using exp_real_norm (-t)
    rw [he]
    have hh := (norm_add_le _ _).trans (add_le_add (hb t ht).1 (hb t ht).2)
    nlinarith [Real.exp_pos (-t)]
  · simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C

lemma realKernel_growing_integrable (q v : ℝ → ℂ) {C T : ℝ}
    (hT : 0 ≤ T) (hv : IntegrableOn v (Ici T)) (hq : ContinuousOn q (Ici T))
    (hb : ∀ t : ℝ, T ≤ t → ‖q t‖ ≤ C) :
    IntegrableOn (realKernel q v 1) (Ici T) := by
  have hc : ContinuousOn (fun t : ℝ => Complex.exp (-(t : ℂ)) * q t / 2) (Ici T) := by
    have he : Continuous (fun t : ℝ => Complex.exp (-(t : ℂ))) := by fun_prop
    exact (he.continuousOn.mul hq).div_const 2
  have hi := hv.bdd_mul (hc.aestronglyMeasurable measurableSet_Ici)
    (c := C / 2) (by
      apply (ae_restrict_iff' measurableSet_Ici).mpr
      apply ae_of_all
      intro t ht
      rw [norm_div,norm_mul,Complex.norm_ofNat]
      have he : ‖Complex.exp (-(t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        simp only [Complex.neg_re,Complex.ofReal_re]
        linarith [hT.trans ht]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (by simpa using hb t ht))
        (by norm_num))
  change Integrable _ (volume.restrict (Ici T))
  convert hi using 2
  rename_i t
  change Complex.exp (-(t : ℂ)) * v t * q t / 2 = _
  ring

lemma realAmplitude_growing_tail (q p v : ℝ → ℂ) {C T : ℝ}
    (hT : 0 ≤ T) (hv : IntegrableOn v (Ici T)) (hq : ContinuousOn q (Ici T))
    (hb : ∀ t : ℝ, T ≤ t → ‖q t‖ ≤ C ∧ ‖p t‖ ≤ C)
    (hd : ∀ t : ℝ, T ≤ t → HasDerivAt (realAmplitude q p 1) (realKernel q v 1 t) t) :
    ∀ t : ℝ, T ≤ t → realAmplitude q p 1 t = -(∫ u : ℝ in Ioi t, realKernel q v 1 u) := by
  intro t ht
  have hi := realKernel_growing_integrable q v hT hv hq (fun u hu => (hb u hu).1)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u hu => hd u (ht.trans hu))
    (hi.mono_set (fun u hu => ht.trans hu.le)) (realAmplitude_growing_zero q p hb)
  simpa only [zero_sub,neg_neg] using congrArg Neg.neg hh.symm

lemma realAmplitude_finite (q p v : ℝ → ℂ) {T : ℝ}
    (hv : ContinuousOn v (Ici T)) (hq : ContinuousOn q (Ici T))
    (hd : ∀ t : ℝ, T ≤ t → ∀ i : Fin 2,
      HasDerivAt (realAmplitude q p i) (realKernel q v i t) t)
    {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b) (i : Fin 2) :
    realAmplitude q p i b - realAmplitude q p i a = ∫ t : ℝ in a..b, realKernel q v i t := by
  have hc := (realKernel_continuousOn q v hv hq i).mono
    (show Icc a b ⊆ Ici T from fun _ ht => ha.trans ht.1)
  have hi : IntervalIntegrable (realKernel q v i) volume a b := hc.intervalIntegrable_of_Icc hab
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro t ht
  have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
  exact hd t (ha.trans ht'.1) i

lemma realAmplitude_recombine (q p : ℝ → ℂ) (t : ℝ) :
    Complex.exp (-(t : ℂ)) * realAmplitude q p 0 t +
      Complex.exp (t : ℂ) * realAmplitude q p 1 t = q t := by
  change Complex.exp (-(t : ℂ)) * (Complex.exp (t : ℂ) * (q t - p t) / 2) +
    Complex.exp (t : ℂ) * (Complex.exp (-(t : ℂ)) * (q t + p t) / 2) = _
  rw [Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  ring

/-- Ordinary real two-jet ODE data produce the true infinite Robin Green
formula. Exponential boundedness and Green matching are conclusions. -/
theorem real_tail_green_equation (q p v : ℝ → ℂ) {C T : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Ici T)) (hvi : IntegrableOn v (Ici T))
    (hq : ∀ t : ℝ, T ≤ t → HasDerivAt q (p t) t)
    (hp : ∀ t : ℝ, T ≤ t → HasDerivAt p (q t + v t * q t) t)
    (hb : ∀ t : ℝ, T ≤ t → ‖q t‖ ≤ C ∧ ‖p t‖ ≤ C) :
    ∀ t : ℝ, T ≤ t → q t =
      (Real.exp (T - t) : ℂ) * ((q T - p T) / 2) -
        (∫ u : ℝ in Ici T, (Real.exp (-|t - u|) : ℂ) * v u * q u) / 2 := by
  have hqc : ContinuousOn q (Ici T) := fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have hd : ∀ t : ℝ, T ≤ t → ∀ i : Fin 2,
      HasDerivAt (realAmplitude q p i) (realKernel q v i t) t :=
    fun t ht i => realAmplitude_hasDerivAt q p v t (hq t ht) (hp t ht) i
  intro t ht
  have hA := realAmplitude_finite q p v hv hqc hd (a := T) (b := t) le_rfl ht 0
  have hB := realAmplitude_growing_tail q p v hT hvi hqc hb (fun u hu => hd u hu 1) t ht
  have hvq : IntegrableOn (fun u => v u * q u) (Ici T) :=
    hvi.mul_bdd (hqc.aestronglyMeasurable measurableSet_Ici)
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ (fun u hu => (hb u hu).1)))
  have hG := real_green_split (fun u => v u * q u) ht hvq
  have heA : realKernel q v 0 = (fun u : ℝ => -(Complex.exp (u : ℂ) * v u * q u) / 2) := rfl
  have heB : realKernel q v 1 = (fun u : ℝ => Complex.exp (-(u : ℂ)) * v u * q u / 2) := rfl
  rw [heA,intervalIntegral.integral_div,intervalIntegral.integral_neg] at hA
  rw [heB,integral_div] at hB
  have hG' : (∫ u : ℝ in Ici T, (Real.exp (-|t - u|) : ℂ) * v u * q u) =
      Complex.exp (-(t : ℂ)) * (∫ u : ℝ in T..t, Complex.exp (u : ℂ) * v u * q u) +
      Complex.exp (t : ℂ) * (∫ u : ℝ in Ioi t, Complex.exp (-(u : ℂ)) * v u * q u) := by
    simpa only [mul_assoc] using hG
  rw [hG',← realAmplitude_recombine q p t,hB]
  have hAT : realAmplitude q p 0 t = realAmplitude q p 0 T -
      (∫ u : ℝ in T..t, Complex.exp (u : ℂ) * v u * q u) / 2 := by
    linear_combination hA
  rw [hAT]
  have he : (Real.exp (T - t) : ℂ) =
      Complex.exp (-(t : ℂ)) * Complex.exp (T : ℂ) := by
    rw [← Complex.exp_add]
    norm_cast
    congr 1
    ring
  rw [he]
  change Complex.exp (-(t : ℂ)) * (Complex.exp (T : ℂ) * (q T - p T) / 2 - _) + _ = _
  ring

end WP.Analysis.RealTailStable
