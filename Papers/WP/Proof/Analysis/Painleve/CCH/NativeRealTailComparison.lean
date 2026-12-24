import Papers.WP.Proof.Analysis.Painleve.CCH.RealTailZeroUniqueness
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualRealStableParameter

/-! Comparison of two arbitrary actual native ODE solutions on a real tail.
The second function need not be NativeSmall or the canonical solution. -/
noncomputable section
namespace WP.Analysis.PainleveNativeStable
open WP.External.PainleveAnalytic PainleveBorel PainleveNativeParameter
open PainleveNativeAsymptotic RealTailStable Set Filter MeasureTheory
open scoped Topology

def nativePairPotential (h g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (h z + g z) / 2 - 1 / (4 * z ^ 2)

lemma native_pair_root_deriv (h g : ℂ → ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (ha : AnalyticAt ℂ h z) (ga : AnalyticAt ℂ g z)
    (he : deriv (deriv h) z + deriv h z / z - h z - (h z) ^ 2 / 2 -
      (392 / 625 : ℂ) / z ^ 4 = 0)
    (ge : deriv (deriv g) z + deriv g z / z - g z - (g z) ^ 2 / 2 -
      (392 / 625 : ℂ) / z ^ 4 = 0) :
    HasDerivAt (rootJet (fun w => h w - g w))
      ![rootJet (fun w => h w - g w) z 1,
        (1 + nativePairPotential h g z) * rootJet (fun w => h w - g w) z 0] z := by
  have hd := native_difference_equation h g z ha ga he ge
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at hd
  have hde : deriv (deriv (fun w => h w - g w)) z +
      deriv (fun w => h w - g w) z / z -
        (1 + (h z + g z) / 2) * (h z - g z) = 0 := by
    linear_combination -hd
  have hj := rootJet_hasDerivAt (fun w => h w - g w) hz (ha.sub ga) hde
  have hv : 1 + (h z + g z) / 2 - 1 / (4 * z ^ 2) = 1 + nativePairPotential h g z := by
    unfold nativePairPotential
    ring
  rw [hv] at hj
  exact hj

lemma native_pair_potential_continuous (h g : ℂ → ℂ) {T : ℝ} (hT : 0 < T)
    (ha : ∀ t : ℝ, T ≤ t → AnalyticAt ℂ h (t : ℂ) ∧ AnalyticAt ℂ g (t : ℂ)) :
    ContinuousOn (fun t : ℝ => nativePairPotential h g (t : ℂ)) (Ici T) := by
  intro t ht
  have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hT.trans_le ht).ne'
  have hv : AnalyticAt ℂ (nativePairPotential h g) (t : ℂ) :=
    (((ha t ht).1.add (ha t ht).2).div_const (c := 2)).sub
      (analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))
  exact hv.differentiableAt.hasDerivAt.comp_ofReal.continuousAt.continuousWithinAt

/-- Scalar comparison with ordinary bounded square-root jets and an actual
integrable pair potential. No NativeSmall/canonical background is required. -/
theorem native_real_tail_equal_of_root_bounds (h g : ℂ → ℂ) (T : ℝ) (hT : 1 < T)
    (ha : ∀ t : ℝ, T ≤ t → AnalyticAt ℂ h (t : ℂ) ∧ AnalyticAt ℂ g (t : ℂ))
    (he : ∀ t : ℝ, T ≤ t →
      (deriv (deriv h) (t : ℂ) + deriv h (t : ℂ) / (t : ℂ) - h (t : ℂ) -
        (h (t : ℂ)) ^ 2 / 2 - (392 / 625 : ℂ) / (t : ℂ) ^ 4 = 0) ∧
      (deriv (deriv g) (t : ℂ) + deriv g (t : ℂ) / (t : ℂ) - g (t : ℂ) -
        (g (t : ℂ)) ^ 2 / 2 - (392 / 625 : ℂ) / (t : ℂ) ^ 4 = 0))
    (hb : ∃ C : ℝ, ∀ t : ℝ, T ≤ t →
      ‖rootJet (fun w => h w - g w) (t : ℂ) 0‖ ≤ C ∧
      ‖rootJet (fun w => h w - g w) (t : ℂ) 1‖ ≤ C)
    (hvi : IntegrableOn (fun t : ℝ => nativePairPotential h g (t : ℂ)) (Ici T))
    (hzero : Tendsto (fun t : ℝ => Complex.sqrt (t : ℂ) * Complex.exp (t : ℂ) *
      (h (t : ℂ) - g (t : ℂ))) atTop (𝓝 0)) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ t → h (t : ℂ) = g (t : ℂ) := by
  let q := fun t : ℝ => rootJet (fun w => h w - g w) (t : ℂ) 0
  let p := fun t : ℝ => rootJet (fun w => h w - g w) (t : ℂ) 1
  let v := fun t : ℝ => nativePairPotential h g (t : ℂ)
  have hsys (t : ℝ) (ht : T ≤ t) := native_pair_root_deriv h g
    (real_mem_slitPlane ((zero_lt_one.trans hT).trans_le ht))
    (ha t ht).1 (ha t ht).2 (he t ht).1 (he t ht).2
  have hq : ∀ t : ℝ, T ≤ t → HasDerivAt q (p t) t := by
    intro t ht
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using
      (hasDerivAt_pi.mp (hsys t ht) (0 : Fin 2)).comp_ofReal
  have hp : ∀ t : ℝ, T ≤ t → HasDerivAt p (q t + v t * q t) t := by
    intro t ht
    simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,add_mul,one_mul] using
      (hasDerivAt_pi.mp (hsys t ht) (1 : Fin 2)).comp_ofReal
  have hz : Tendsto (fun t : ℝ => Complex.exp (t : ℂ) * q t) atTop (𝓝 0) := by
    convert hzero using 1
    funext t
    change _ * (Complex.sqrt (t : ℂ) * (h (t : ℂ) - g (t : ℂ))) = _
    ring
  obtain ⟨R,hR,hr⟩ := real_tail_zero_unique q p v T
    (native_pair_potential_continuous h g (zero_lt_one.trans hT) ha) hvi hq hp hb hz
  refine ⟨max R T,lt_max_of_lt_left hR,?_⟩
  intro t ht
  have htT := (le_max_right R T).trans ht
  have hq0 := (hr t ((le_max_left R T).trans ht)).1
  change Complex.sqrt (t : ℂ) * (h (t : ℂ) - g (t : ℂ)) = 0 at hq0
  have hs : Complex.sqrt (t : ℂ) ≠ 0 := by
    intro hh
    have heq := principalSqrt_sq (t : ℂ)
    rw [hh,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at heq
    exact (Complex.ofReal_ne_zero.mpr ((zero_lt_one.trans hT).trans_le htT).ne') heq.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hq0).resolve_left hs)

/-- An ordinary inverse-square bound on both scalar solutions and first
jets supplies every bounded-jet and integrability input of the comparison. -/
lemma native_pair_small_inputs (h g : ℂ → ℂ) {T : ℝ} (hT : 1 < T)
    (ha : ∀ t : ℝ, T ≤ t → AnalyticAt ℂ h (t : ℂ) ∧ AnalyticAt ℂ g (t : ℂ))
    (hs : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, T ≤ t →
      ‖h (t : ℂ)‖ ≤ C / t ^ 2 ∧ ‖g (t : ℂ)‖ ≤ C / t ^ 2 ∧
      ‖deriv h (t : ℂ)‖ ≤ C / t ^ 2 ∧ ‖deriv g (t : ℂ)‖ ≤ C / t ^ 2) :
    (∃ C : ℝ, ∀ t : ℝ, T ≤ t →
      ‖rootJet (fun w => h w - g w) (t : ℂ) 0‖ ≤ C ∧
      ‖rootJet (fun w => h w - g w) (t : ℂ) 1‖ ≤ C) ∧
    IntegrableOn (fun t : ℝ => nativePairPotential h g (t : ℂ)) (Ici T) := by
  obtain ⟨C,hC,hs⟩ := hs
  constructor
  · refine ⟨4 * C,?_⟩
    intro t ht
    have hbound := hs t ht
    have hd : ‖h (t : ℂ) - g (t : ℂ)‖ ≤ (2 * C) / t ^ 2 := by
      calc
        _ ≤ ‖h (t : ℂ)‖ + ‖g (t : ℂ)‖ := norm_sub_le _ _
        _ ≤ C / t ^ 2 + C / t ^ 2 := add_le_add hbound.1 hbound.2.1
        _ = _ := by ring
    have hd' : ‖deriv (fun w => h w - g w) (t : ℂ)‖ ≤ (2 * C) / t ^ 2 := by
      rw [deriv_fun_sub (ha t ht).1.differentiableAt (ha t ht).2.differentiableAt]
      exact (norm_sub_le _ _).trans ((add_le_add hbound.2.2.1 hbound.2.2.2).trans_eq (by ring))
    have hj := rootJet_real_bound (fun w => h w - g w) (by positivity : 0 ≤ 2 * C)
      (by positivity : 0 ≤ 2 * C) (hT.le.trans ht) hd hd'
    exact ⟨hj.1.trans (by linarith),by linarith [hj.2]⟩
  · have hc := native_pair_potential_continuous h g (zero_lt_one.trans hT) ha
    have hi := (integrable_inverse_square (zero_lt_one.trans hT)).const_mul (2 * C + 1)
    apply hi.mono' (hc.aestronglyMeasurable measurableSet_Ici)
    apply (ae_restrict_iff' measurableSet_Ici).mpr
    apply ae_of_all
    intro t ht
    have ht0 : 0 < t := (zero_lt_one.trans hT).trans_le ht
    have hb := hs t ht
    change ‖(h (t : ℂ) + g (t : ℂ)) / 2 - 1 / (4 * (t : ℂ) ^ 2)‖ ≤ _
    calc
      _ ≤ (‖h (t : ℂ)‖ + ‖g (t : ℂ)‖) / 2 + 1 / (4 * t ^ 2) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_div,Complex.norm_ofNat]
          exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
        · simp only [norm_div,norm_one,norm_mul,norm_pow,Complex.norm_ofNat,
            Complex.norm_of_nonneg ht0.le]
          rfl
      _ ≤ (C / t ^ 2 + C / t ^ 2) / 2 + 1 / (4 * t ^ 2) := by
        gcongr
        · exact hb.1
        · exact hb.2.1
      _ ≤ (2 * C + 1) * (1 / t ^ 2) := by
        field_simp
        nlinarith

/-- Two arbitrary actual scalar native ODE solutions with the same relative
positive-axis amplitude agree on a real tail. The reference b is arbitrary. -/
theorem native_real_tail_equal_of_same_amplitude (h g b : ℂ → ℂ) (L : ℂ) (T : ℝ)
    (hT : 1 < T)
    (ha : ∀ t : ℝ, T ≤ t → AnalyticAt ℂ h (t : ℂ) ∧ AnalyticAt ℂ g (t : ℂ))
    (he : ∀ t : ℝ, T ≤ t →
      (deriv (deriv h) (t : ℂ) + deriv h (t : ℂ) / (t : ℂ) - h (t : ℂ) -
        (h (t : ℂ)) ^ 2 / 2 - (392 / 625 : ℂ) / (t : ℂ) ^ 4 = 0) ∧
      (deriv (deriv g) (t : ℂ) + deriv g (t : ℂ) / (t : ℂ) - g (t : ℂ) -
        (g (t : ℂ)) ^ 2 / 2 - (392 / 625 : ℂ) / (t : ℂ) ^ 4 = 0))
    (hs : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, T ≤ t →
      ‖h (t : ℂ)‖ ≤ C / t ^ 2 ∧ ‖g (t : ℂ)‖ ≤ C / t ^ 2 ∧
      ‖deriv h (t : ℂ)‖ ≤ C / t ^ 2 ∧ ‖deriv g (t : ℂ)‖ ≤ C / t ^ 2)
    (hL : Tendsto (fun t : ℝ => Complex.sqrt (t : ℂ) * Complex.exp (t : ℂ) *
      (h (t : ℂ) - b (t : ℂ))) atTop (𝓝 L))
    (gL : Tendsto (fun t : ℝ => Complex.sqrt (t : ℂ) * Complex.exp (t : ℂ) *
      (g (t : ℂ) - b (t : ℂ))) atTop (𝓝 L)) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ t → h (t : ℂ) = g (t : ℂ) := by
  obtain ⟨hb,hi⟩ := native_pair_small_inputs h g hT ha hs
  apply native_real_tail_equal_of_root_bounds h g T hT ha he hb hi
  have hz := hL.sub gL
  simp only [sub_self] at hz
  convert hz using 1
  funext t
  ring

/-- A sector-produced second solution may be compared with an arbitrary
NativeSmall h using the already constructed actual real parameter. The second
solution's ODE and ordinary bounds remain explicit mathematical inputs. -/
theorem native_real_tail_equal_of_actual_parameter (s : Side) (h g : ℂ → ℂ)
    (hn : NativeSmall s h) (T : ℝ) (hT : 1 < T)
    (ha : ∀ t : ℝ, T ≤ t → AnalyticAt ℂ h (t : ℂ) ∧ AnalyticAt ℂ g (t : ℂ))
    (he : ∀ t : ℝ, T ≤ t →
      (deriv (deriv h) (t : ℂ) + deriv h (t : ℂ) / (t : ℂ) - h (t : ℂ) -
        (h (t : ℂ)) ^ 2 / 2 - (392 / 625 : ℂ) / (t : ℂ) ^ 4 = 0) ∧
      (deriv (deriv g) (t : ℂ) + deriv g (t : ℂ) / (t : ℂ) - g (t : ℂ) -
        (g (t : ℂ)) ^ 2 / 2 - (392 / 625 : ℂ) / (t : ℂ) ^ 4 = 0))
    (hs : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, T ≤ t →
      ‖h (t : ℂ)‖ ≤ C / t ^ 2 ∧ ‖g (t : ℂ)‖ ≤ C / t ^ 2 ∧
      ‖deriv h (t : ℂ)‖ ≤ C / t ^ 2 ∧ ‖deriv g (t : ℂ)‖ ≤ C / t ^ 2)
    (gL : Tendsto (fun t : ℝ => Complex.sqrt (t : ℂ) * Complex.exp (t : ℂ) *
      (g (t : ℂ) - actualNativeSolution s (t : ℂ)))
      atTop (𝓝 (actualRealStableParameter s h))) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ t → h (t : ℂ) = g (t : ℂ) :=
  native_real_tail_equal_of_same_amplitude h g (actualNativeSolution s)
    (actualRealStableParameter s h) T hT ha he hs
    (actualRealStableParameter_spec s h hn).1 gL

end WP.Analysis.PainleveNativeStable
