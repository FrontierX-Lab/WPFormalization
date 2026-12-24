import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionRadialGaussian
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The actual three-dimensional pinned bridge avoids zero in the
open interpolation interval. A Hölder path visiting zero forces a
positive length of occupation in a small-radius set. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

private abbrev Excursion := C(ℝ, ℝ)
private abbrev excursionMeasure := normalizedExcursionRadialBridgeLaw.toMeasure

private abbrev innerTimeMeasure (η : ℝ) : Measure ℝ :=
  volume.restrict (Icc (η/2) (1-η/2))

private def occupancy (η r : ℝ) (e : Excursion) : ℝ≥0∞ :=
  innerTimeMeasure η {x : ℝ | e x ≤ r}

private def belowRadius (r : ℝ) : Set (Excursion × ℝ) :=
  {p | p.1 p.2 ≤ r}

private theorem measurableSet_belowRadius (r : ℝ) : MeasurableSet (belowRadius r) :=
  measurableSet_le (by fun_prop) measurable_const

private theorem measurable_occupancy (η r : ℝ) : Measurable (occupancy η r) :=
  measurable_measure_prodMk_left (ν := innerTimeMeasure η) (measurableSet_belowRadius r)

private theorem occupancy_expectation (η : ℝ) (hη : 0 < η) (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ e, occupancy η r e ∂excursionMeasure ≤ ENNReal.ofReal ((2*r/(η/2))^(3 : ℕ)) := by
  let ν := innerTimeMeasure η
  let J : Set ℝ := Icc (η/2) (1-η/2)
  change ∫⁻ e, ν (Prod.mk e ⁻¹' belowRadius r) ∂excursionMeasure ≤ _
  rw [← Measure.prod_apply (measurableSet_belowRadius r),
    Measure.prod_apply_symm (measurableSet_belowRadius r)]
  have hν : ν univ ≤ 1 := by
    change (volume.restrict J) univ ≤ 1
    rw [Measure.restrict_apply_univ]
    calc
      _ ≤ volume (Icc (0 : ℝ) 1) := measure_mono fun x hx =>
        ⟨(by positivity : 0 ≤ η/2).trans hx.1, hx.2.trans (by linarith)⟩
      _ = 1 := by simp [Real.volume_Icc]
  apply le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((2*r/(η/2))^(3 : ℕ))) _)
  · change ∫⁻ _, ENNReal.ofReal ((2*r/(η/2))^(3 : ℕ)) ∂ν ≤ _
    rw [lintegral_const]
    have hBound : ENNReal.ofReal ((2*r/(η/2))^(3 : ℕ)) * ν univ ≤
        ENNReal.ofReal ((2*r/(η/2))^(3 : ℕ)) * 1 := by gcongr
    simpa only [mul_one] using hBound
  · have ha := ae_restrict_mem (μ := volume) (measurableSet_Icc (a := η/2) (b := 1-η/2))
    filter_upwards [ha] with t ht
    have htI : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨(show 0 < η/2 by positivity).trans_le ht.1, ht.2.trans_lt (by linarith)⟩
    have hs : η/2 ≤ Real.sqrt (t*(1-t)) := by
      have hh := mul_le_mul ht.1 (show η/2 ≤ 1-t by linarith [ht.2])
        (show 0 ≤ η/2 by positivity) htI.1.le
      have h := Real.sqrt_le_sqrt hh
      rwa [← pow_two, Real.sqrt_sq (by positivity : 0 ≤ η/2)] at h
    change excursionMeasure {e : Excursion | e t ≤ r} ≤ _
    exact (normalizedExcursion_small_radius_le t htI r).trans
      ((pow_le_pow_left' (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hs)) 3).trans_eq
          (ENNReal.ofReal_pow (by positivity) 3).symm)

private def boundedZeroEvent (η : ℝ) (K : ℝ≥0) : Set Excursion :=
  {e | HolderOnWith K (3/8) e (Icc 0 1) ∧ ∃ t ∈ Icc η (1-η), e t = 0}

private theorem boundedZeroEvent_measure_zero (η : ℝ) (hη : 0 < η) (K : ℝ≥0) :
    excursionMeasure (boundedZeroEvent η K) = 0 := by
  apply le_antisymm ?_ bot_le
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.zero_ne_top).mp
  rw [ENNReal.toReal_zero]
  apply le_of_forall_pos_le_add
  intro ε hε
  let c := ((2*(K : ℝ))/(η/2))^(3 : ℕ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let u := min 1 (min (η/2) (ε / (c+1)))
  have hu : 0 < u := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hu₁ : u ≤ 1 := min_le_left _ _
  have huη : u ≤ η/2 := (min_le_right _ _).trans (min_le_left _ _)
  have he : c*u ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < c+1)).mp
      ((min_le_right 1 _).trans (min_le_right (η/2) (ε/(c+1))))
    have h' : u*(c+1) ≤ ε := h
    nlinarith
  let w := u^(8 : ℕ)
  let r := (K : ℝ)*u^(3 : ℕ)
  have hw : 0 < w := pow_pos hu _
  have hwη : w ≤ η/2 := by
    apply le_trans ?_ huη
    calc
      w = u*u^(7 : ℕ) := by dsimp [w]; ring
      _ ≤ u*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hu.le hu₁) hu.le
      _ = u := mul_one _
  have hwRpow : w ^ (3/8 : ℝ) = u^(3 : ℕ) := by
    dsimp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num [Real.rpow_natCast]
  have hSub : boundedZeroEvent η K ⊆ {e | ENNReal.ofReal w ≤ occupancy η r e} := by
    rintro e ⟨he, x, hx, hxzero⟩
    let S := Icc x (x+w)
    have hS : S ⊆ Icc (η/2) (1-η/2) := by
      intro y hy
      exact ⟨(by linarith [hx.1] : η/2 ≤ x).trans hy.1,
        hy.2.trans (by linarith [hx.2, hwη])⟩
    have hR : S ⊆ {y : ℝ | e y ≤ r} := by
      intro y hy
      have hY : y ∈ Icc (0 : ℝ) 1 := by
        have H := hS hy
        exact ⟨(by positivity : 0 ≤ η/2).trans H.1, H.2.trans (by linarith)⟩
      have hX : x ∈ Icc (0 : ℝ) 1 := ⟨hη.le.trans hx.1, hx.2.trans (by linarith)⟩
      have hd : dist y x ≤ w := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
        linarith [hy.2]
      have h := he.dist_le_of_le hY hX hd
      rw [Real.dist_eq, hxzero, sub_zero] at h
      norm_num [hwRpow] at h
      exact (le_abs_self _).trans (by simpa only [r] using h)
    calc
      ENNReal.ofReal w = innerTimeMeasure η S := by
        change _ = (volume.restrict (Icc (η/2) (1-η/2))) (Icc x (x+w))
        rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hS, Real.volume_Icc]
        ring_nf
      _ ≤ occupancy η r e := measure_mono hR
  have hM := meas_ge_le_lintegral_div (μ := excursionMeasure)
    (measurable_occupancy η r).aemeasurable (ε := ENNReal.ofReal w)
    (ENNReal.ofReal_pos.2 hw).ne' ENNReal.ofReal_ne_top
  have hOcc := occupancy_expectation η hη r (by dsimp [r]; positivity)
  have hFinal : excursionMeasure (boundedZeroEvent η K) ≤ ENNReal.ofReal (c*u) := by
    refine (measure_mono hSub).trans (hM.trans ?_)
    refine (?_ : _ ≤ ENNReal.ofReal ((2*r/(η/2))^(3 : ℕ)) / ENNReal.ofReal w).trans_eq ?_
    · gcongr
    rw [← ENNReal.ofReal_div_of_pos hw]
    congr 1
    dsimp only [r, w, c]
    field_simp [hu.ne', hη.ne']
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hFinal).trans
    (by rw [ENNReal.toReal_ofReal (mul_nonneg hc hu.le), zero_add]; exact he)

private theorem ae_avoids_zero_on_margin (η : ℝ) (hη : 0 < η) :
    ∀ᵐ e ∂excursionMeasure, ∀ x ∈ Icc η (1-η), e x ≠ 0 := by
  have hBad (N : ℕ) : ∀ᵐ e ∂excursionMeasure, e ∉ boundedZeroEvent η (N : ℝ≥0) := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_mem_eq] using boundedZeroEvent_measure_zero η hη (N : ℝ≥0)
  filter_upwards [ae_all_iff.mpr hBad, ae_strongHolder_normalizedExcursion] with e hBadE hE
  obtain ⟨K, hK⟩ := hE
  obtain ⟨N, hN⟩ := exists_nat_ge K
  intro x hx he
  exact hBadE N ⟨hK.mono_const hN, x, hx, he⟩

/-- The actual normalized radial bridge is strictly positive at every
interior time on a single probability-one set. -/
theorem ae_positive_interior_normalizedExcursion :
    ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure, ∀ x ∈ Ioo (0 : ℝ) 1, 0 < e x := by
  let η (n : ℕ) : ℝ := ((n : ℝ)+3)⁻¹
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hMargins := ae_all_iff.mpr fun n => ae_avoids_zero_on_margin (η n) (hη n)
  filter_upwards [hMargins, ae_holder_normalizedExcursionRadialBridgeLaw] with e hMargin hNonneg
  intro x hx
  have hmin : 0 < min x (1-x) := lt_min hx.1 (sub_pos.mpr hx.2)
  obtain ⟨n, hn⟩ := exists_nat_gt (min x (1-x))⁻¹
  have hEnlarge : (min x (1-x))⁻¹ < (n : ℝ)+3 := by linarith
  have hBound : η n ≤ min x (1-x) := by
    have h' := inv_anti₀ (inv_pos.mpr hmin) hEnlarge.le
    simpa only [η, inv_inv] using h'
  have hx' : x ∈ Icc (η n) (1-η n) :=
    ⟨hBound.trans (min_le_left _ _), by linarith [hBound.trans (min_le_right _ _)]⟩
  exact (hNonneg.1 x ⟨hx.1.le,hx.2.le⟩).lt_of_ne (hMargin n x hx').symm

end WP.V5.Brownian.TangentCoding
