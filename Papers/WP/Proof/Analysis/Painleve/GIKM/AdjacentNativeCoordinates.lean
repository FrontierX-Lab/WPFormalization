import Papers.WP.Proof.Analysis.Painleve.CommonPainleveRealization
import Papers.WP.Proof.Analysis.Painleve.GIKMAlgebraicRotation

/-! The actual principal native coordinate selects the adjacent index one
on the upper side. No equality with a lateral solution is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveAdjacentActual
open Complex Set Filter PainleveNativeActual PainleveGIKMActual
open WP.External.PainleveAnalytic hiding action
open scoped Topology

lemma fifthRoot_ray (t θ : ℝ) (ht : 0 < t) (hθl : -Real.pi < θ) (hθu : θ ≤ Real.pi) :
    fifthRoot (ray θ t) = polarPower (t / action) θ (1 / 5) := by
  have hr : 0 < t / action := div_pos ht action_pos
  have he : ray θ t / (action : ℂ) =
      ((t / action : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    unfold ray
    push_cast
    ring
  unfold fifthRoot
  rw [he, Complex.log_ofReal_mul hr (Complex.exp_ne_zero _),
    Complex.log_exp (by simpa using hθl) (by simpa using hθu)]
  unfold polarPower
  have hp : ((Real.log (t / action) : ℂ) + Complex.I * (θ : ℂ)) / 5 =
      ((Real.log (t / action) * (1 / 5 : ℝ) : ℝ) : ℂ) +
        Complex.I * (((1 / 5 : ℝ) * θ : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [Real.rpow_eq_pow]
  rw [hp, Complex.exp_add, Real.rpow_def_of_pos hr, Complex.ofReal_exp]

lemma fifthRoot_ray_pow (t θ : ℝ) (ht : 0 < t) (hθl : -Real.pi < θ)
    (hθu : θ ≤ Real.pi) (n : ℕ) :
    fifthRoot (ray θ t) ^ n = polarPower (t / action) θ ((n : ℝ) / 5) := by
  rw [fifthRoot_ray t θ ht hθl hθu]
  unfold polarPower
  rw [mul_pow]
  have hr : 0 < t / action := div_pos ht action_pos
  have hp : (Real.rpow (t / action) (1 / 5)) ^ n =
      Real.rpow (t / action) ((n : ℝ) / 5) := by
    simp only [Real.rpow_eq_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have he : (Complex.exp (Complex.I * (((1 / 5 : ℝ) * θ : ℝ) : ℂ))) ^ n =
      Complex.exp (Complex.I * ((((n : ℝ) / 5) * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he, ← Complex.ofReal_pow, hp]

lemma coordinate_ray (t θ : ℝ) (ht : 0 < t) (hθl : -Real.pi < θ) (hθu : θ ≤ Real.pi) :
    coordinate (ray θ t) = ray (4 * θ / 5) (Real.rpow (t / action) (4 / 5)) := by
  have h := fifthRoot_ray_pow t θ ht hθl hθu 4
  simpa only [coordinate, polarPower, ray, Nat.cast_ofNat,
    show (4 / 5 : ℝ) * θ = 4 * θ / 5 by ring] using h

lemma coordinate_radius_eventually_large (R : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → R < Real.rpow (t / action) (4 / 5) := by
  have hdiv : Tendsto (fun t : ℝ => t / action) atTop atTop :=
    Filter.Tendsto.atTop_div_const action_pos tendsto_id
  have hpow : Tendsto (fun t : ℝ => Real.rpow (t / action) (4 / 5)) atTop atTop := by
    simpa only [Real.rpow_eq_pow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp hdiv
  have he : ∀ᶠ t : ℝ in atTop, R < Real.rpow (t / action) (4 / 5) :=
    (tendsto_atTop.1 hpow (R + 1)).mono (fun _ ht => lt_of_lt_of_le (by linarith) ht)
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  refine ⟨max 1 T, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t ht
  exact hT t ((le_max_right _ _).trans ht)

/-- The original full upper native interval maps inside the original k=1
sector, with an explicit admissible margin. -/
theorem coordinate_maps_upper_sector (ε R : ℝ) (hε : 0 < ε) (hεπ : ε < Real.pi / 4) :
    ∃ T : ℝ, 0 < T ∧ ∀ x ∈ nativeDomain .upper ε T,
      coordinate x ∈ gikmSector 1 (2 * ε / 5) R := by
  obtain ⟨T, hT, hRadius⟩ := coordinate_radius_eventually_large R
  refine ⟨T, hT, ?_⟩
  rintro x ⟨t, θ, ht, hθl, hθu, rfl⟩
  simp only [sideSign, one_mul] at hθl hθu
  have hLo : -Real.pi < θ := by linarith [Real.pi_pos]
  have hHi : θ < Real.pi := by linarith [Real.pi_pos]
  refine ⟨Real.rpow (t / action) (4 / 5), 4 * θ / 5, hRadius t ht.le, ?_, ?_,
    coordinate_ray t θ (hT.trans ht) hLo hHi.le⟩
  · norm_num
    linarith
  · norm_num
    linarith [Real.pi_pos]

/-- The transform of the actual index one function has all original upper
native analytic neighborhoods. -/
theorem family_one_native_analytic (ε : ℝ) (hε : 0 < ε) (hεπ : ε < Real.pi / 4) :
    ∃ T : ℝ, 0 < T ∧ AnalyticOnNhd ℂ (nativeTransform (family 1))
      (nativeDomain .upper ε T) := by
  obtain ⟨R, _hR, hU⟩ := family_sector_analytic 1 (2 * ε / 5)
    (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨T, hT, hMap⟩ := coordinate_maps_upper_sector ε R hε hεπ
  refine ⟨T, hT, ?_⟩
  intro x hx
  have hslit := PainleveBorel.nativeDomain_coordinate_slit .upper hε hT hx
  exact nativeTransform_analyticAt (family 1) x (slit_input_ne_zero hslit) hslit
    (hU _ (hMap x hx))

end WP.Analysis.PainleveAdjacentActual
