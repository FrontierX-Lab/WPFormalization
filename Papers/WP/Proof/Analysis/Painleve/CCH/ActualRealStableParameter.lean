import Papers.WP.Proof.Analysis.Painleve.CCH.StableGreenZeroUniqueness
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeStableAmplitude

/-! The parameter is the unique actual positive-real-axis amplitude limit.
Zero amplitude then forces equality with the same-side actual canonical native
solution on a positive real tail. Anti-Stokes identification is not asserted. -/
noncomputable section
namespace WP.Analysis.PainleveNativeStable
open WP.External.PainleveAnalytic PainleveBorel PainleveNativeParameter StableGreen
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

def actualRealStableParameter (s : Side) (h : ℂ → ℂ) : ℂ := by
  classical
  exact if hn : NativeSmall s h then Classical.choose (nativeSmall_real_stable_mode s h hn) else 0

/-- The chosen value comes from the proved real amplitude limit, including
its actual first derivative control, rather than a prescribed zero set. -/
theorem actualRealStableParameter_spec (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    Tendsto (fun t : ℝ => Complex.sqrt (t : ℂ) * Complex.exp (t : ℂ) *
      (h (t : ℂ) - actualNativeSolution s (t : ℂ)))
      atTop (𝓝 (actualRealStableParameter s h)) ∧
    Tendsto (fun t : ℝ => Complex.sqrt (t : ℂ) * Complex.exp (t : ℂ) *
      deriv (fun z => h z - actualNativeSolution s z) (t : ℂ))
      atTop (𝓝 (-actualRealStableParameter s h)) := by
  classical
  unfold actualRealStableParameter
  rw [dite_eq_left hn]
  exact Classical.choose_spec (nativeSmall_real_stable_mode s h hn)

theorem actualRealStableParameter_unique (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h)
    (L : ℂ)
    (hL : Tendsto (fun t : ℝ => Complex.sqrt (t : ℂ) * Complex.exp (t : ℂ) *
      (h (t : ℂ) - actualNativeSolution s (t : ℂ))) atTop (𝓝 L)) :
    L = actualRealStableParameter s h :=
  tendsto_nhds_unique hL (actualRealStableParameter_spec s h hn).1

theorem actualRealStableParameter_canonical (s : Side) :
    actualRealStableParameter s (actualNativeSolution s) = 0 := by
  symm
  apply actualRealStableParameter_unique s (actualNativeSolution s)
    (actualNativeSolution_nativeSmall s) 0
  simpa only [sub_self,mul_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))

theorem actualRealStableParameter_of_not_nativeSmall (s : Side) (h : ℂ → ℂ)
    (hn : ¬NativeSmall s h) : actualRealStableParameter s h = 0 := by
  classical
  unfold actualRealStableParameter
  rw [dite_eq_right hn]

/-- Zero is the genuine real amplitude condition. The real comparison tail
is derived using the same actual potential with its proved small L1 norm. -/
theorem actualRealStableParameter_zero_tail (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h)
    (hzero : actualRealStableParameter s h = 0) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t →
      h (t : ℂ) = actualNativeSolution s (t : ℂ) := by
  obtain ⟨S,hS,hv,hvi,hsmall⟩ := nativePotential_small_integrable_tail s h hn
    (1 / 2) (by norm_num)
  obtain ⟨C,R,_hC,_hR,_hv0,_hi0,_hsmall0,hb⟩ := nativeDelta_stable_tail_data s h hn
  let T := max S R
  have hST : S ≤ T := le_max_left _ _
  have hRT : R ≤ T := le_max_right _ _
  have hT : 1 < T := hS.trans_le hST
  let d := nativeDelta s h
  let v := fun t : ℝ => nativePotential s h (t : ℂ)
  have hv' : ContinuousOn v (Ici T) := hv.mono (Ici_subset_Ici.mpr hST)
  have hi' : IntegrableOn v (Ici T) := hvi.mono_set (Ici_subset_Ici.mpr hST)
  have hs' : (∫ t : ℝ in Ici T, ‖v t‖) ≤ 1 / 2 :=
    (setIntegral_mono_set hvi.norm (ae_of_all _ (fun _ => norm_nonneg _))
      (ae_of_all _ (Ici_subset_Ici.mpr hST))).trans hsmall.le
  have hq : ContinuousOn (fun t : ℝ => rootJet d (t : ℂ) 0) (Ici T) :=
    rootJet_real_continuousOn d (fun t ht => ⟨_,(hb t (hRT.trans ht)).2⟩) 0
  let u : Tail T →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => rootJet d (t : ℂ) 0) (continuousOn_iff_continuous_domRestrict.mp hq)
    C (fun t => (hb t (hRT.trans t.property)).1 0)
  have hd : ∀ t : ℝ, T ≤ t → ∀ i : Fin 2,
      HasDerivAt (fun r : ℝ => eigenAmplitude d i (r : ℂ))
        (eigenKernel d (v t) i (t : ℂ)) t := by
    intro t ht i
    exact (eigenAmplitude_hasDerivAt d (hb t (hRT.trans ht)).2 i).comp_ofReal
  have hgreen := rootJet_green_equation d v (zero_lt_one.trans hT).le hv' hi' hq
    (fun t ht => (hb t (hRT.trans ht)).1) hd
  let c := (rootJet d (T : ℂ) 0 - rootJet d (T : ℂ) 1) / 2
  have hvsub : Integrable (fun r : Tail T => v r) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ici).mp hi'
  have hssub : (∫ r : Tail T, ‖v r‖) ≤ 1 / 2 := by
    change (∫ r : Ici T, ‖v r‖) ≤ 1 / 2
    rw [integral_subtype (measurableSet_Ici (a := T)) (fun r : ℝ => ‖v r‖)]
    exact hs'
  have hu : ∀ t : Tail T, u t = downWeight T t * c -
      (∫ r : Tail T, greenKernel false t r * v r * u r) / 2 := by
    intro t
    change rootJet d (t : ℂ) 0 = (Real.exp (T - t) : ℂ) * c -
      (∫ r : Ici T, (Real.exp (-|(t : ℝ) - r|) : ℂ) * v r * rootJet d (r : ℂ) 0) / 2
    rw [integral_subtype (measurableSet_Ici (a := T))
      (fun r : ℝ => (Real.exp (-|(t : ℝ) - r|) : ℂ) * v r * rootJet d (r : ℂ) 0)]
    exact hgreen t t.property
  have hz := (actualRealStableParameter_spec s h hn).1
  rw [hzero] at hz
  have hz' : Tendsto (fun t : ℝ => Complex.exp (t : ℂ) * u (tailClip T t))
      atTop (𝓝 0) := by
    apply hz.congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    have hc : tailClip T t = (⟨t,ht⟩ : Tail T) := Subtype.ext (max_eq_right ht)
    rw [hc]
    change _ = Complex.exp (t : ℂ) * (Complex.sqrt (t : ℂ) *
      (h (t : ℂ) - actualNativeSolution s (t : ℂ)))
    ring
  have hu0 := bounded_green_zero_amplitude (fun r : Tail T => v r) hvsub hssub c u hu hz'
  refine ⟨T,zero_lt_one.trans hT,?_⟩
  intro t ht
  have hq0 := congrArg (fun f : Tail T →ᵇ ℂ => f ⟨t,ht⟩) hu0
  change Complex.sqrt (t : ℂ) * nativeDelta s h (t : ℂ) = 0 at hq0
  have ht0 : 0 < t := (zero_lt_one.trans hT).trans_le ht
  have hsqrt : Complex.sqrt (t : ℂ) ≠ 0 := by
    intro he
    have hh := principalSqrt_sq (t : ℂ)
    rw [he,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
    exact (Complex.ofReal_ne_zero.mpr ht0.ne') hh.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hq0).resolve_left hsqrt)

end WP.Analysis.PainleveNativeStable
