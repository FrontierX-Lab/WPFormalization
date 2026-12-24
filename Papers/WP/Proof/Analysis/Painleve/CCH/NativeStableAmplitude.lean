import Papers.WP.Proof.Analysis.Painleve.CCH.NativeStableTailBounds
import Papers.WP.Proof.Analysis.Painleve.CCH.StableGreenResolution

/-! Actual bounded NativeSmall differences satisfy the Robin Green equation.
The growing endpoint is removed from proved bounds, never from an assumed
exponential estimate. This module is confined to the positive real axis. -/
noncomputable section
namespace WP.Analysis.PainleveNativeStable
open WP.External.PainleveAnalytic PainleveNativeParameter PainleveBorel StableGreen
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

lemma exp_real_norm (t : ℝ) : ‖Complex.exp (t : ℂ)‖ = Real.exp t := by
  rw [Complex.norm_exp, Complex.ofReal_re]

/-- All inputs of the stable-mode analysis are proved for the same original
h and its same-side actual canonical function. -/
theorem nativeDelta_stable_tail_data (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ C T : ℝ, 0 < C ∧ 1 < T ∧
      ContinuousOn (fun t : ℝ => nativePotential s h (t : ℂ)) (Ici T) ∧
      IntegrableOn (fun t : ℝ => nativePotential s h (t : ℂ)) (Ici T) ∧
      (∫ t : ℝ in Ici T, ‖nativePotential s h (t : ℂ)‖) ≤ 1 ∧
      ∀ t : ℝ, T ≤ t →
        (∀ i : Fin 2, ‖rootJet (nativeDelta s h) (t : ℂ) i‖ ≤ C) ∧
        HasDerivAt (rootJet (nativeDelta s h))
          ![rootJet (nativeDelta s h) (t : ℂ) 1,
            (1 + nativePotential s h (t : ℂ)) * rootJet (nativeDelta s h) (t : ℂ) 0]
          (t : ℂ) := by
  obtain ⟨R,hR,hv,hvi,hsmall⟩ := nativePotential_small_integrable_tail s h hn 1 (by norm_num)
  obtain ⟨S,_hS,hj⟩ := nativeDelta_real_root_system s h hn
  obtain ⟨C,U,hC,_hU,hb⟩ := nativeDelta_rootJet_bounded s h hn
  let T := max R (max S U)
  have hRT : R ≤ T := le_max_left _ _
  have hST : S ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hUT : U ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hsub : Ici T ⊆ Ici R := Ici_subset_Ici.mpr hRT
  refine ⟨C,T,hC,hR.trans_le hRT,hv.mono hsub,hvi.mono_set hsub,?_,?_⟩
  · exact (setIntegral_mono_set hvi.norm (ae_of_all _ (fun _ => norm_nonneg _))
      (ae_of_all _ hsub)).trans hsmall.le
  · intro t ht
    exact ⟨hb t (hUT.trans ht),(hj t (hST.trans ht)).1⟩

lemma rootJet_real_continuousOn (d : ℂ → ℂ) {T : ℝ}
    (hj : ∀ t : ℝ, T ≤ t → ∃ p : Fin 2 → ℂ, HasDerivAt (rootJet d) p (t : ℂ))
    (i : Fin 2) : ContinuousOn (fun t : ℝ => rootJet d (t : ℂ) i) (Ici T) := by
  intro t ht
  obtain ⟨p,hp⟩ := hj t ht
  exact ((hasDerivAt_pi.mp hp i).comp_ofReal.continuousAt).continuousWithinAt

lemma eigenKernel_real_continuousOn (d : ℂ → ℂ) (v : ℝ → ℂ) {T : ℝ}
    (hv : ContinuousOn v (Ici T))
    (hq : ContinuousOn (fun t : ℝ => rootJet d (t : ℂ) 0) (Ici T)) (i : Fin 2) :
    ContinuousOn (fun t : ℝ => eigenKernel d (v t) i (t : ℂ)) (Ici T) := by
  have hp : Continuous (fun t : ℝ => Complex.exp (t : ℂ)) := by fun_prop
  have hm : Continuous (fun t : ℝ => Complex.exp (-(t : ℂ))) := by fun_prop
  fin_cases i
  · exact (((hp.continuousOn.mul hv).mul hq).neg).div_const 2
  · exact ((hm.continuousOn.mul hv).mul hq).div_const 2

/-- Polynomial boundedness removes the growing exponential homogeneous mode. -/
theorem eigenAmplitude_growing_zero (d : ℂ → ℂ) {C T : ℝ}
    (hb : ∀ t : ℝ, T ≤ t → ∀ i : Fin 2, ‖rootJet d (t : ℂ) i‖ ≤ C) :
    Tendsto (fun t : ℝ => eigenAmplitude d 1 (t : ℂ)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun t : ℝ => C * Real.exp (-t))
  · filter_upwards [eventually_ge_atTop T] with t ht
    change ‖Complex.exp (-(t : ℂ)) *
      (rootJet d (t : ℂ) 0 + rootJet d (t : ℂ) 1) / 2‖ ≤ _
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    have he : ‖Complex.exp (-(t : ℂ))‖ = Real.exp (-t) := by
      simpa only [Complex.ofReal_neg] using exp_real_norm (-t)
    rw [he]
    have hh := (norm_add_le _ _).trans (add_le_add (hb t ht 0) (hb t ht 1))
    nlinarith [Real.exp_pos (-t)]
  · simpa only [mul_zero] using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C

lemma eigenKernel_growing_integrable (d : ℂ → ℂ) (v : ℝ → ℂ) {C T : ℝ}
    (hT : 0 ≤ T) (hv : IntegrableOn v (Ici T))
    (hq : ContinuousOn (fun t : ℝ => rootJet d (t : ℂ) 0) (Ici T))
    (hb : ∀ t : ℝ, T ≤ t → ‖rootJet d (t : ℂ) 0‖ ≤ C) :
    IntegrableOn (fun t : ℝ => eigenKernel d (v t) 1 (t : ℂ)) (Ici T) := by
  have hc : ContinuousOn (fun t : ℝ =>
      Complex.exp (-(t : ℂ)) * rootJet d (t : ℂ) 0 / 2) (Ici T) := by
    have he : Continuous (fun t : ℝ => Complex.exp (-(t : ℂ))) := by fun_prop
    exact (he.continuousOn.mul hq).div_const 2
  have hi := hv.bdd_mul (hc.aestronglyMeasurable measurableSet_Ici)
    (c := C / 2) (by
      apply (ae_restrict_iff' measurableSet_Ici).mpr
      apply ae_of_all
      intro t ht
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      have he : ‖Complex.exp (-(t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        simp only [Complex.neg_re, Complex.ofReal_re]
        linarith [hT.trans ht]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (by simpa using hb t ht))
        (by norm_num))
  change Integrable _ (volume.restrict (Ici T))
  convert hi using 2
  rename_i t
  change Complex.exp (-(t : ℂ)) * v t * rootJet d (t : ℂ) 0 / 2 = _
  ring

/-- True infinite growing-mode tail identity; convergence follows from actual
boundedness and the actual integrable potential. -/
theorem eigenAmplitude_growing_tail (d : ℂ → ℂ) (v : ℝ → ℂ) {C T : ℝ}
    (hT : 0 ≤ T) (hv : IntegrableOn v (Ici T))
    (hq : ContinuousOn (fun t : ℝ => rootJet d (t : ℂ) 0) (Ici T))
    (hb : ∀ t : ℝ, T ≤ t → ∀ i : Fin 2, ‖rootJet d (t : ℂ) i‖ ≤ C)
    (hd : ∀ t : ℝ, T ≤ t → HasDerivAt (fun u : ℝ => eigenAmplitude d 1 (u : ℂ))
      (eigenKernel d (v t) 1 (t : ℂ)) t) :
    ∀ t : ℝ, T ≤ t → eigenAmplitude d 1 (t : ℂ) =
      -(∫ u : ℝ in Ioi t, eigenKernel d (v u) 1 (u : ℂ)) := by
  intro t ht
  have hi := eigenKernel_growing_integrable d v hT hv hq (fun u hu => hb u hu 0)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u hu => hd u (ht.trans hu))
    (hi.mono_set (fun u hu => ht.trans hu.le)) (eigenAmplitude_growing_zero d hb)
  simpa only [zero_sub, neg_neg] using congrArg Neg.neg hh.symm

lemma eigenAmplitude_finite (d : ℂ → ℂ) (v : ℝ → ℂ) {T : ℝ}
    (hv : ContinuousOn v (Ici T))
    (hq : ContinuousOn (fun t : ℝ => rootJet d (t : ℂ) 0) (Ici T))
    (hd : ∀ t : ℝ, T ≤ t → ∀ i : Fin 2,
      HasDerivAt (fun u : ℝ => eigenAmplitude d i (u : ℂ))
        (eigenKernel d (v t) i (t : ℂ)) t)
    {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b) (i : Fin 2) :
    eigenAmplitude d i (b : ℂ) - eigenAmplitude d i (a : ℂ) =
      ∫ t : ℝ in a..b, eigenKernel d (v t) i (t : ℂ) := by
  have hc := (eigenKernel_real_continuousOn d v hv hq i).mono
    (show Icc a b ⊆ Ici T from fun _ ht => ha.trans ht.1)
  have hi : IntervalIntegrable (fun t : ℝ => eigenKernel d (v t) i (t : ℂ))
      volume a b := hc.intervalIntegrable_of_Icc hab
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro t ht
  have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
  exact hd t (ha.trans ht'.1) i

lemma real_green_split (f : ℝ → ℂ) {T t : ℝ} (ht : T ≤ t)
    (hf : IntegrableOn f (Ici T)) :
    (∫ u : ℝ in Ici T, (Real.exp (-|t - u|) : ℂ) * f u) =
      Complex.exp (-(t : ℂ)) * (∫ u : ℝ in T..t, Complex.exp (u : ℂ) * f u) +
      Complex.exp (t : ℂ) * (∫ u : ℝ in Ioi t, Complex.exp (-(u : ℂ)) * f u) := by
  let G := fun u : ℝ => (Real.exp (-|t - u|) : ℂ) * f u
  have hgc : Continuous (fun u : ℝ => (Real.exp (-|t - u|) : ℂ)) := by fun_prop
  have hgn : ∀ u : ℝ, ‖(Real.exp (-|t - u|) : ℂ)‖ ≤ 1 := by
    intro u
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hgi : IntegrableOn G (Ici T) := hf.bdd_mul hgc.aestronglyMeasurable
    (Filter.Eventually.of_forall hgn)
  have hl : (∫ u : ℝ in T..t, G u) = Complex.exp (-(t : ℂ)) *
      (∫ u : ℝ in T..t, Complex.exp (u : ℂ) * f u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Icc T t := by simpa only [uIcc_of_le ht] using hu
    dsimp only [G]
    rw [abs_of_nonneg (sub_nonneg.mpr hu'.2)]
    have he : (Real.exp (-(t - u)) : ℂ) =
        Complex.exp (-(t : ℂ)) * Complex.exp (u : ℂ) := by
      rw [← Complex.exp_add]
      norm_cast
      congr 1
      ring
    rw [he]
    ring
  have hh : (∫ u : ℝ in Ioi t, G u) = Complex.exp (t : ℂ) *
      (∫ u : ℝ in Ioi t, Complex.exp (-(u : ℂ)) * f u) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only [G]
    rw [abs_of_nonpos (sub_nonpos.mpr hu.le)]
    have he : (Real.exp (-(-(t - u))) : ℂ) =
        Complex.exp (t : ℂ) * Complex.exp (-(u : ℂ)) := by
      rw [← Complex.exp_add]
      norm_cast
      congr 1
      ring
    rw [he]
    ring
  have hp := intervalIntegral.integral_interval_add_Ioi
    (hgi.mono_set Ioi_subset_Ici_self)
    (hgi.mono_set (fun u hu => ht.trans hu.le))
  rw [hl,hh] at hp
  simpa only [G, integral_Ici_eq_integral_Ioi] using hp.symm

lemma eigen_recombine (d : ℂ → ℂ) (z : ℂ) :
    Complex.exp (-z) * eigenAmplitude d 0 z +
      Complex.exp z * eigenAmplitude d 1 z = rootJet d z 0 := by
  change Complex.exp (-z) * (Complex.exp z * (rootJet d z 0 - rootJet d z 1) / 2) +
    Complex.exp z * (Complex.exp (-z) * (rootJet d z 0 + rootJet d z 1) / 2) = _
  rw [Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  ring

/-- Exact Robin Green representation, obtained from finite FTC and the true
zero growing endpoint. Its boundary coefficient is (q(T)-q'(T))/2. -/
theorem rootJet_green_equation (d : ℂ → ℂ) (v : ℝ → ℂ) {C T : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Ici T)) (hvi : IntegrableOn v (Ici T))
    (hq : ContinuousOn (fun t : ℝ => rootJet d (t : ℂ) 0) (Ici T))
    (hb : ∀ t : ℝ, T ≤ t → ∀ i : Fin 2, ‖rootJet d (t : ℂ) i‖ ≤ C)
    (hd : ∀ t : ℝ, T ≤ t → ∀ i : Fin 2,
      HasDerivAt (fun u : ℝ => eigenAmplitude d i (u : ℂ))
        (eigenKernel d (v t) i (t : ℂ)) t) :
    ∀ t : ℝ, T ≤ t → rootJet d (t : ℂ) 0 =
      (Real.exp (T - t) : ℂ) * ((rootJet d (T : ℂ) 0 - rootJet d (T : ℂ) 1) / 2) -
        (∫ u : ℝ in Ici T,
          (Real.exp (-|t - u|) : ℂ) * v u * rootJet d (u : ℂ) 0) / 2 := by
  intro t ht
  have hA := eigenAmplitude_finite d v hv hq hd (a := T) (b := t) le_rfl ht 0
  have hB := eigenAmplitude_growing_tail d v hT hvi hq hb
    (fun u hu => hd u hu 1) t ht
  have hvq : IntegrableOn (fun u : ℝ => v u * rootJet d (u : ℂ) 0) (Ici T) :=
    hvi.mul_bdd (hq.aestronglyMeasurable measurableSet_Ici)
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ (fun u hu => hb u hu 0)))
  have hG := real_green_split (fun u => v u * rootJet d (u : ℂ) 0) ht hvq
  have heA : (fun u : ℝ => eigenKernel d (v u) 0 (u : ℂ)) =
      (fun u : ℝ => -(Complex.exp (u : ℂ) * v u * rootJet d (u : ℂ) 0) / 2) := rfl
  have heB : (fun u : ℝ => eigenKernel d (v u) 1 (u : ℂ)) =
      (fun u : ℝ => Complex.exp (-(u : ℂ)) * v u * rootJet d (u : ℂ) 0 / 2) := rfl
  rw [heA,intervalIntegral.integral_div,intervalIntegral.integral_neg] at hA
  rw [heB,integral_div] at hB
  have hG' : (∫ u : ℝ in Ici T,
      (Real.exp (-|t - u|) : ℂ) * v u * rootJet d (u : ℂ) 0) =
      Complex.exp (-(t : ℂ)) *
        (∫ u : ℝ in T..t, Complex.exp (u : ℂ) * v u * rootJet d (u : ℂ) 0) +
      Complex.exp (t : ℂ) *
        (∫ u : ℝ in Ioi t, Complex.exp (-(u : ℂ)) * v u * rootJet d (u : ℂ) 0) := by
    simpa only [mul_assoc] using hG
  rw [hG', ← eigen_recombine d (t : ℂ), hB]
  have hAT : eigenAmplitude d 0 (t : ℂ) = eigenAmplitude d 0 (T : ℂ) -
      (∫ u : ℝ in T..t, Complex.exp (u : ℂ) * v u * rootJet d (u : ℂ) 0) / 2 := by
    linear_combination hA
  rw [hAT]
  have he : (Real.exp (T - t) : ℂ) =
      Complex.exp (-(t : ℂ)) * Complex.exp (T : ℂ) := by
    rw [← Complex.exp_add]
    norm_cast
    congr 1
    ring
  rw [he]
  change Complex.exp (-(t : ℂ)) *
    (Complex.exp (T : ℂ) * (rootJet d (T : ℂ) 0 - rootJet d (T : ℂ) 1) / 2 - _) + _ = _
  ring

/-- The actual scalar difference, as a bounded tail function, is the descend
of a genuinely bounded weighted Green solution. -/
theorem nativeDelta_weighted_realization (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ T : ℝ, 1 < T ∧ ∃ w : Tail T →ᵇ ℂ, ∃ L : ℂ,
      (∀ (t : ℝ) (ht : T ≤ t), rootJet (nativeDelta s h) (t : ℂ) 0 =
        (Real.exp (T - t) : ℂ) * w ⟨t,ht⟩) ∧
      Tendsto (fun t : ℝ => w (tailClip T t)) atTop (𝓝 L) := by
  obtain ⟨C,T,hC,hT,hv,hvi,hsmall,hb⟩ := nativeDelta_stable_tail_data s h hn
  let d := nativeDelta s h
  let v := fun t : ℝ => nativePotential s h (t : ℂ)
  have hq : ContinuousOn (fun t : ℝ => rootJet d (t : ℂ) 0) (Ici T) :=
    rootJet_real_continuousOn d (fun t ht => ⟨_,(hb t ht).2⟩) 0
  let u : Tail T →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => rootJet d (t : ℂ) 0) (continuousOn_iff_continuous_domRestrict.mp hq)
    C (fun t => (hb t t.property).1 0)
  have hd : ∀ t : ℝ, T ≤ t → ∀ i : Fin 2,
      HasDerivAt (fun r : ℝ => eigenAmplitude d i (r : ℂ))
        (eigenKernel d (v t) i (t : ℂ)) t := by
    intro t ht i
    exact (eigenAmplitude_hasDerivAt d (hb t ht).2 i).comp_ofReal
  have hgreen := rootJet_green_equation d v (zero_lt_one.trans hT).le hv hvi hq
    (fun t ht => (hb t ht).1) hd
  let c := (rootJet d (T : ℂ) 0 - rootJet d (T : ℂ) 1) / 2
  have hvsub : Integrable (fun r : Tail T => v r) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ici).mp hvi
  have hssub : (∫ r : Tail T, ‖v r‖) ≤ 1 := by
    change (∫ r : Ici T, ‖v r‖) ≤ 1
    rw [integral_subtype (measurableSet_Ici (a := T)) (fun r : ℝ => ‖v r‖)]
    exact hsmall
  have hu : ∀ t : Tail T, u t = downWeight T t * c -
      (∫ r : Tail T, greenKernel false t r * v r * u r) / 2 := by
    intro t
    have hh := hgreen t t.property
    change rootJet d (t : ℂ) 0 = (Real.exp (T - t) : ℂ) * c -
      (∫ r : Ici T, (Real.exp (-|(t : ℝ) - r|) : ℂ) * v r *
        rootJet d (r : ℂ) 0) / 2
    rw [integral_subtype (measurableSet_Ici (a := T))
      (fun r : ℝ => (Real.exp (-|(t : ℝ) - r|) : ℂ) * v r * rootJet d (r : ℂ) 0)]
    exact hh
  obtain ⟨w,hew,hl⟩ := bounded_green_has_stable_amplitude (fun r : Tail T => v r)
    hvsub hssub c u hu
  refine ⟨T,hT,w,_,?_,hl⟩
  intro t ht
  exact congrArg (fun f : Tail T →ᵇ ℂ => f ⟨t,ht⟩) hew

/-- Finite real-axis stable amplitude for every original NativeSmall; no
exponential estimate or coefficient match is included as a hypothesis. -/
theorem nativeDelta_real_amplitude_limit (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ L : ℂ, Tendsto (fun t : ℝ =>
      Complex.exp (t : ℂ) * Complex.sqrt (t : ℂ) * nativeDelta s h (t : ℂ))
      atTop (𝓝 L) := by
  obtain ⟨T,_hT,w,L,he,hl⟩ := nativeDelta_weighted_realization s h hn
  refine ⟨Complex.exp (T : ℂ) * L,?_⟩
  apply (tendsto_const_nhds.mul hl).congr'
  filter_upwards [eventually_ge_atTop T] with t ht
  have hh := he t ht
  have hexp : Complex.exp (t : ℂ) * (Real.exp (T - t) : ℂ) = Complex.exp (T : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  change Complex.exp (T : ℂ) * w (tailClip T t) = _
  have hc : tailClip T t = (⟨t,ht⟩ : Tail T) := Subtype.ext (max_eq_right ht)
  rw [hc, ← hexp, mul_assoc, ← hh]
  change _ * (Complex.sqrt (t : ℂ) * nativeDelta s h (t : ℂ)) = _
  ring

lemma rootJet_weighted_growing_zero (d : ℂ → ℂ) (v : ℝ → ℂ) {C T U : ℝ}
    (hT : 0 ≤ T) (hUT : U ≤ T) (hvi : IntegrableOn v (Ici T))
    (hq : ContinuousOn (fun t : ℝ => rootJet d (t : ℂ) 0) (Ici T))
    (hb : ∀ t : ℝ, T ≤ t → ∀ i : Fin 2, ‖rootJet d (t : ℂ) i‖ ≤ C)
    (hd : ∀ t : ℝ, T ≤ t → HasDerivAt (fun r : ℝ => eigenAmplitude d 1 (r : ℂ))
      (eigenKernel d (v t) 1 (t : ℂ)) t)
    (w : Tail U →ᵇ ℂ)
    (hw : ∀ (t : ℝ) (ht : U ≤ t), rootJet d (t : ℂ) 0 =
      (Real.exp (U - t) : ℂ) * w ⟨t,ht⟩) :
    Tendsto (fun t : ℝ => Complex.exp (t : ℂ) *
      (rootJet d (t : ℂ) 0 + rootJet d (t : ℂ) 1)) atTop (𝓝 0) := by
  have hB := eigenAmplitude_growing_tail d v hT hvi hq hb hd
  have hibare : IntegrableOn
      (fun u : ℝ => Complex.exp (-(u : ℂ)) * v u * rootJet d (u : ℂ) 0) (Ici T) := by
    have hi := (eigenKernel_growing_integrable d v hT hvi hq
      (fun u hu => hb u hu 0)).const_mul (2 : ℂ)
    change Integrable _ (volume.restrict (Ici T))
    convert hi using 2
    rename_i u
    change _ = 2 * (Complex.exp (-(u : ℂ)) * v u * rootJet d (u : ℂ) 0 / 2)
    ring
  have hivn : IntegrableOn (fun u : ℝ => ‖v u‖) (Ici T) := hvi.norm
  apply squeeze_zero_norm' (a := fun t : ℝ =>
    Real.exp U * ‖w‖ * ∫ u : ℝ in Ioi t, ‖v u‖)
  · filter_upwards [eventually_ge_atTop T] with t ht
    have hh := hB t ht
    have hrel : Complex.exp (t : ℂ) *
        (rootJet d (t : ℂ) 0 + rootJet d (t : ℂ) 1) =
        -(Complex.exp (t : ℂ) ^ 2 *
          ∫ u : ℝ in Ioi t, Complex.exp (-(u : ℂ)) * v u * rootJet d (u : ℂ) 0) := by
      calc
        _ = 2 * Complex.exp (t : ℂ) ^ 2 * eigenAmplitude d 1 (t : ℂ) := by
          change _ = 2 * Complex.exp (t : ℂ) ^ 2 *
            (Complex.exp (-(t : ℂ)) * (_ + _) / 2)
          rw [Complex.exp_neg]
          field_simp [Complex.exp_ne_zero]
        _ = _ := by
          rw [hh]
          rw [show (fun u : ℝ => eigenKernel d (v u) 1 (u : ℂ)) =
            (fun u : ℝ => Complex.exp (-(u : ℂ)) * v u * rootJet d (u : ℂ) 0 / 2) from rfl,
            integral_div]
          ring
    have his : IntegrableOn (fun u : ℝ => Complex.exp (t : ℂ) ^ 2 *
        (Complex.exp (-(u : ℂ)) * v u * rootJet d (u : ℂ) 0)) (Ioi t) :=
      (hibare.mono_set (fun u hu => ht.trans hu.le)).const_mul _
    rw [hrel,norm_neg,← integral_const_mul]
    calc
      _ ≤ ∫ u : ℝ in Ioi t, ‖Complex.exp (t : ℂ) ^ 2 *
          (Complex.exp (-(u : ℂ)) * v u * rootJet d (u : ℂ) 0)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ in Ioi t, Real.exp U * ‖w‖ * ‖v u‖ := by
        apply integral_mono_ae his.norm
          ((hivn.mono_set (fun u hu => ht.trans hu.le)).const_mul _)
        apply (ae_restrict_iff' measurableSet_Ioi).mpr
        apply ae_of_all
        intro u hu
        have huU : U ≤ u := hUT.trans (ht.trans hu.le)
        have hqu : ‖rootJet d (u : ℂ) 0‖ ≤ Real.exp (U - u) * ‖w‖ := by
          rw [hw u huU,norm_mul,Complex.norm_real,Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm ⟨u,huU⟩)
            (Real.exp_pos _).le
        have hexp : Real.exp t ^ 2 * Real.exp (-u) * Real.exp (U - u) ≤ Real.exp U := by
          rw [pow_two,← Real.exp_add,← Real.exp_add,← Real.exp_add]
          exact Real.exp_le_exp.mpr (by have htu : t < u := hu; linarith)
        dsimp only
        rw [norm_mul,norm_pow,exp_real_norm,norm_mul,norm_mul,
          Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
        calc
          _ ≤ Real.exp t ^ 2 *
              (Real.exp (-u) * ‖v u‖ * (Real.exp (U - u) * ‖w‖)) := by gcongr
          _ = (Real.exp t ^ 2 * Real.exp (-u) * Real.exp (U - u)) * (‖v u‖ * ‖w‖) := by ring
          _ ≤ Real.exp U * (‖v u‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_right hexp (by positivity)
          _ = _ := by ring
      _ = _ := integral_const_mul _ _
  · simpa only [mul_zero, id_eq] using
      (tendsto_integral_Ioi_zero (μ := volume) (f := fun u : ℝ => ‖v u‖) tendsto_id).const_mul
        (Real.exp U * ‖w‖)

/-- The full real-axis stable-mode jet, still for every original NativeSmall. -/
theorem nativeDelta_real_stable_jet (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ L : ℂ,
      Tendsto (fun t : ℝ => Complex.exp (t : ℂ) * rootJet (nativeDelta s h) (t : ℂ) 0)
        atTop (𝓝 L) ∧
      Tendsto (fun t : ℝ => Complex.exp (t : ℂ) * rootJet (nativeDelta s h) (t : ℂ) 1)
        atTop (𝓝 (-L)) := by
  obtain ⟨U,_hU,w,L,he,hl⟩ := nativeDelta_weighted_realization s h hn
  obtain ⟨C,R,hC,hR,_hv,hvi,_hsmall,hb⟩ := nativeDelta_stable_tail_data s h hn
  let T := max R U
  have hRT : R ≤ T := le_max_left _ _
  have hUT : U ≤ T := le_max_right _ _
  have hT : 0 ≤ T := (zero_lt_one.trans hR).le.trans hRT
  have hq : ContinuousOn (fun t : ℝ => rootJet (nativeDelta s h) (t : ℂ) 0) (Ici T) :=
    rootJet_real_continuousOn (nativeDelta s h)
      (fun t ht => ⟨_,(hb t (hRT.trans ht)).2⟩) 0
  have hg := rootJet_weighted_growing_zero (nativeDelta s h)
    (fun t : ℝ => nativePotential s h (t : ℂ)) hT hUT
    (hvi.mono_set (Ici_subset_Ici.mpr hRT)) hq
    (fun t ht => (hb t (hRT.trans ht)).1)
    (fun t ht => (eigenAmplitude_hasDerivAt (nativeDelta s h)
      (hb t (hRT.trans ht)).2 1).comp_ofReal) w he
  have h0 : Tendsto (fun t : ℝ => Complex.exp (t : ℂ) *
      rootJet (nativeDelta s h) (t : ℂ) 0) atTop (𝓝 (Complex.exp (U : ℂ) * L)) := by
    apply (tendsto_const_nhds.mul hl).congr'
    filter_upwards [eventually_ge_atTop U] with t ht
    have hh := he t ht
    have hexp : Complex.exp (t : ℂ) * (Real.exp (U - t) : ℂ) = Complex.exp (U : ℂ) := by
      rw [Complex.ofReal_exp,← Complex.exp_add]
      congr 1
      push_cast
      ring
    change Complex.exp (U : ℂ) * w (tailClip U t) = _
    have hc : tailClip U t = (⟨t,ht⟩ : Tail U) := Subtype.ext (max_eq_right ht)
    rw [hc,hh,← mul_assoc,hexp]
  refine ⟨_,h0,?_⟩
  have hp := hg.sub h0
  simp only [zero_sub] at hp
  convert hp using 1
  funext t
  ring

/-- The requested original scalar amplitude and its genuine first derivative
control. The canonical comparison is same-side and uses the original functions. -/
theorem nativeSmall_real_stable_mode (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ L : ℂ,
      Tendsto (fun t : ℝ => Complex.sqrt (t : ℂ) * Complex.exp (t : ℂ) *
        (h (t : ℂ) - actualNativeSolution s (t : ℂ))) atTop (𝓝 L) ∧
      Tendsto (fun t : ℝ => Complex.sqrt (t : ℂ) * Complex.exp (t : ℂ) *
        deriv (fun z => h z - actualNativeSolution s z) (t : ℂ)) atTop (𝓝 (-L)) := by
  obtain ⟨L,h0,h1⟩ := nativeDelta_real_stable_jet s h hn
  have hinv : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Complex.ofReal_inv,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hc : Tendsto (fun t : ℝ => Complex.exp (t : ℂ) *
      rootJet (nativeDelta s h) (t : ℂ) 0 / (2 * (t : ℂ))) atTop (𝓝 0) := by
    have hh := (h0.mul hinv).div_const 2
    simp only [mul_zero,zero_div] at hh
    convert hh using 1
    funext t
    ring
  refine ⟨L,?_,?_⟩
  · convert h0 using 1
    funext t
    change _ = Complex.exp (t : ℂ) * (Complex.sqrt (t : ℂ) * _)
    unfold nativeDelta
    ring
  · have hh := h1.sub hc
    simp only [sub_zero] at hh
    convert hh using 1
    funext t
    change _ = Complex.exp (t : ℂ) * (Complex.sqrt (t : ℂ) *
      (deriv (nativeDelta s h) (t : ℂ) + nativeDelta s h (t : ℂ) / (2 * (t : ℂ)))) - _
    unfold nativeDelta
    simp only [rootJet, Matrix.cons_val_zero]
    ring

end WP.Analysis.PainleveNativeStable
