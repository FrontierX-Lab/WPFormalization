import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWienerCanonical
import Math.Probability.BrownianMinimumReflection
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Transience of the actual three independent real Wiener coordinates.
The integer sample has a summable small-cube bound. Unit-interval deviations
are controlled on the same Wiener space by the proved reflection law. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory WithLp WP.Probability.Wiener
open scoped ENNReal NNReal Topology

namespace WP.V5.Brownian.TangentCoding

/-- The centered Gaussian mass of a symmetric interval, bounded by its
length times the inverse standard deviation. -/
theorem gaussianReal_zero_small_interval (v : ℝ≥0) (hv : v ≠ 0)
    (r : ℝ) :
    gaussianReal 0 v (Icc (-r) r) ≤ ENNReal.ofReal (2 * r / Real.sqrt (v : ℝ)) := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hroot : Real.sqrt (v : ℝ) ≤ Real.sqrt (2 * Real.pi * v) := by
    apply Real.sqrt_le_sqrt
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ hv'.le
  have hPDF (x : ℝ) : gaussianPDF 0 v x ≤ ENNReal.ofReal ((Real.sqrt (v : ℝ))⁻¹) := by
    apply ENNReal.ofReal_le_ofReal
    rw [gaussianPDFReal_def]
    have hh : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    exact (mul_le_of_le_one_right (by positivity) hh).trans
      (inv_anti₀ (Real.sqrt_pos.2 hv') hroot)
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ measurableSet_Icc]
  apply (lintegral_mono hPDF).trans_eq
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private def normalMoment16 : ℝ≥0∞ :=
  ∫⁻ x : ℝ, (ENNReal.ofReal |x|) ^ (16 : ℕ) ∂gaussianReal 0 1

private lemma normalMoment16_ne_top : normalMoment16 ≠ ∞ := by
  have hLp : MemLp (fun x : ℝ => x) 16 (gaussianReal 0 1) :=
    IsGaussian.memLp_id _ _ (by norm_num)
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (p := (16 : ℝ≥0∞)) (by norm_num) (by norm_num) hLp.eLpNorm_lt_top
  simpa [normalMoment16, Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat] using h.ne

private lemma normal_tail16 (a : ℝ) (ha : 0 < a) :
    gaussianReal 0 1 (Ioi a) ≤ normalMoment16 / (ENNReal.ofReal a) ^ (16 : ℕ) := by
  have h := meas_ge_le_lintegral_div (μ := gaussianReal 0 1)
    (f := fun x : ℝ => (ENNReal.ofReal |x|) ^ (16 : ℕ))
    (by fun_prop) (pow_ne_zero _ (by exact ne_of_gt (ENNReal.ofReal_pos.mpr ha)))
    (by finiteness : (ENNReal.ofReal a) ^ (16 : ℕ) ≠ ∞)
  apply (measure_mono ?_).trans h
  intro x hx
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal ((mem_Ioi.mp hx).le.trans (le_abs_self x))) _

private abbrev Path := C(ℝ≥0, ℝ)

private def wiener : Measure Path := standardWienerPathLaw.toMeasure

private instance : IsProbabilityMeasure wiener := standardWienerPathLaw.prop

private def oneSidedExcursion (n : ℝ≥0) (a : ℝ) (s : ℝ) : Set Path :=
  {w | ∃ t : ℝ≥0, t ≤ 1 ∧ s * (w (n+t) - w n) < -a}

private lemma measurableSet_oneSidedExcursion (n : ℝ≥0) (a s : ℝ) :
    MeasurableSet (oneSidedExcursion n a s) := by
  have hSet : oneSidedExcursion n a s = ⋃ t : Iic (1 : ℝ≥0),
      {w : Path | s * (w (n+t.val) - w n) < -a} := by
    ext w
    simp [oneSidedExcursion]
  rw [hSet]
  apply IsOpen.measurableSet
  apply isOpen_iUnion
  intro t
  exact isOpen_lt (by fun_prop) continuous_const

private lemma oneSidedExcursion_measure_eq (n : ℝ≥0) (a : ℝ) (ha : 0 ≤ a)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    wiener (oneSidedExcursion n a s) = 2 * gaussianReal 0 1 (Ioi a) := by
  have hW : IsBrownianReal (fun t (w : Path) => w t) wiener :=
    coordinate_isBrownian_standardWienerPathLaw
  have hS := hW.shift n
  have hB : IsBrownianReal (fun t (w : Path) => s * (w (n+t) - w n)) wiener := by
    rcases hs with rfl | rfl
    · simpa only [one_mul] using hS
    · have hneg := hS.neg
      change IsBrownianReal (fun t (w : Path) => -(w (n+t) - w n)) wiener at hneg
      simpa only [neg_one_mul] using hneg
  have h := (WP.Probability.BrownianReflection.minimum_reflection wiener _ hB a ha).1
  have hCompl : {w : Path | ∀ t : ℝ≥0, t ≤ 1 → -a ≤ s * (w (n+t) - w n)} =
      (oneSidedExcursion n a s)ᶜ := by
    ext w
    simp [oneSidedExcursion, not_lt]
  rw [hCompl, probReal_compl_eq_one_sub (measurableSet_oneSidedExcursion _ _ _),
    show Iic a = (Ioi a)ᶜ by ext x; simp, probReal_compl_eq_one_sub measurableSet_Ioi] at h
  have hReal : (wiener (oneSidedExcursion n a s)).toReal = (2 * gaussianReal 0 1 (Ioi a)).toReal := by
    rw [ENNReal.toReal_mul]
    change wiener.real (oneSidedExcursion n a s) = _ * (gaussianReal 0 1).real (Ioi a)
    norm_num
    linarith
  exact (ENNReal.ofReal_toReal (by finiteness)).symm.trans
    ((congrArg ENNReal.ofReal hReal).trans (ENNReal.ofReal_toReal (by finiteness)))


private def start (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1

private def displacement (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (1 / 8 : ℝ)

private lemma displacement_pos (n : ℕ) : 0 < displacement n := by
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma displacement_ge_one (n : ℕ) : 1 ≤ displacement n := by
  exact Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by norm_num)

private lemma displacement_pow16 (n : ℕ) :
    displacement n ^ (16 : ℕ) = ((n : ℝ) + 1) ^ (2 : ℕ) := by
  rw [displacement, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) + 1)]
  norm_num [Real.rpow_two]

private lemma summable_shifted_rpow (p : ℝ) (hp : p < -1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr hp)

private lemma ae_eventually_no_oneSidedExcursion (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∀ᵐ w ∂wiener, ∀ᶠ n : ℕ in atTop, w ∉ oneSidedExcursion (start n) (displacement n) s := by
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top
    (((summable_shifted_rpow (-2) (by norm_num)).mul_left (2 * normalMoment16.toReal)).tsum_ofReal_ne_top)
  apply ENNReal.tsum_le_tsum
  intro n
  have hp := displacement_pos n
  rw [oneSidedExcursion_measure_eq _ _ hp.le s hs]
  calc
    _ ≤ 2 * (normalMoment16 / (ENNReal.ofReal (displacement n)) ^ (16 : ℕ)) :=
      by gcongr; exact normal_tail16 _ hp
    _ = ENNReal.ofReal ((2 * normalMoment16.toReal) * ((n : ℝ) + 1) ^ (-2 : ℝ)) := by
      rw [← ENNReal.ofReal_pow hp.le, displacement_pow16,
        ← ENNReal.ofReal_toReal normalMoment16_ne_top, ← ENNReal.ofReal_div_of_pos (by positivity)]
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1), Real.rpow_two]
      rw [div_eq_mul_inv, mul_assoc, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

private def smallAtStart (R : ℕ) (n : ℕ) : Set RadialWienerCoordinates :=
  univ.pi (fun _ : Fin 3 => (fun w : Path => w (start n)) ⁻¹'
    Icc (-(R + displacement n : ℝ)) (R + displacement n))

private lemma smallAtStart_measure_le (R n : ℕ) :
    radialWienerCoordinatesLaw (smallAtStart R n) ≤
      ENNReal.ofReal ((2 * ((R : ℝ) + 1)) ^ (3 : ℕ) * ((n : ℝ) + 1) ^ (-9 / 8 : ℝ)) := by
  let q : Set Path := (fun w => w (start n)) ⁻¹'
    Icc (-(R + displacement n : ℝ)) (R + displacement n)
  change (Measure.pi fun _ : Fin 3 => wiener) (univ.pi fun _ : Fin 3 => q) ≤ _
  rw [Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hW : IsBrownianReal (fun t (w : Path) => w t) wiener :=
    coordinate_isBrownian_standardWienerPathLaw
  have hc : wiener q ≤ ENNReal.ofReal (2 * (R + displacement n) / Real.sqrt ((n : ℝ) + 1)) := by
    dsimp only [q]
    rw [← Measure.map_apply (ContinuousMap.measurable_eval _) measurableSet_Icc,
      (hW.toIsPreBrownianReal.hasLaw_eval (start n)).map_eq]
    simpa only [start, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      gaussianReal_zero_small_interval (start n) (by dsimp [start]; positivity)
        (R + displacement n)
  let x := (n : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  have hscale : 2 * ((R : ℝ) + displacement n) / Real.sqrt x ≤
      2 * ((R : ℝ) + 1) * x ^ (-3 / 8 : ℝ) := by
    have hbase : (R : ℝ) + displacement n ≤ ((R : ℝ) + 1) * displacement n := by
      nlinarith [mul_nonneg hR (sub_nonneg.mpr (displacement_ge_one n))]
    calc
      _ ≤ (2 * ((R : ℝ) + 1) * displacement n) / Real.sqrt x :=
        div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, show displacement n = x ^ (1 / 8 : ℝ) from rfl,
          ← Real.rpow_sub hx]
        norm_num
  refine (pow_le_pow_left' (hc.trans (ENNReal.ofReal_le_ofReal hscale)) 3).trans_eq ?_
  have hpow : (x ^ (-3 / 8 : ℝ)) ^ (3 : ℕ) = x ^ (-9 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, hpow]

private lemma ae_eventually_no_smallAtStart (R : ℕ) :
    ∀ᵐ B ∂radialWienerCoordinatesLaw, ∀ᶠ n : ℕ in atTop, B ∉ smallAtStart R n := by
  apply ae_eventually_notMem
  apply ne_top_of_le_ne_top
    (((summable_shifted_rpow (-9 / 8 : ℝ) (by norm_num)).mul_left
      ((2 * ((R : ℝ) + 1)) ^ (3 : ℕ))).tsum_ofReal_ne_top)
  exact ENNReal.tsum_le_tsum (smallAtStart_measure_le R)

private lemma ae_eventually_no_unit_excursions :
    ∀ᵐ B ∂radialWienerCoordinatesLaw, ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin 3, B i ∉ oneSidedExcursion (start n) (displacement n) 1 ∧
        B i ∉ oneSidedExcursion (start n) (displacement n) (-1) := by
  have h (i : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ∀ᵐ B ∂radialWienerCoordinatesLaw, ∀ᶠ n : ℕ in atTop,
        B i ∉ oneSidedExcursion (start n) (displacement n) s :=
    (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae
      (ae_eventually_no_oneSidedExcursion s hs)
  have h' (i : Fin 3) := (h i 1 (Or.inl rfl)).and (h i (-1) (Or.inr rfl))
  filter_upwards [ae_all_iff.mpr h'] with B hB
  exact eventually_all.mpr (fun i => (hB i).1.and (hB i).2)

/-- The original radial Wiener law uses three independent standard
coordinates. Its radius escapes every bounded set along all real times. -/
theorem actual_radialWiener_escapes : ClassicalRadialWienerEscapes := by
  have h := ae_all_iff.mpr ae_eventually_no_smallAtStart
  filter_upwards [h, ae_eventually_no_unit_excursions] with B hSmall hInc
  apply tendsto_atTop.mpr
  intro r
  obtain ⟨R, hR⟩ := exists_nat_ge r
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hSmall R).and hInc)
  refine eventually_atTop.mpr ⟨start N, ?_⟩
  intro t ht
  let m := ⌊(t : ℝ)⌋₊
  let n := m - 1
  have hm : N + 1 ≤ m := by
    apply Nat.le_floor
    simpa only [start, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, Nat.cast_add,
      Nat.cast_one] using (NNReal.coe_le_coe.mpr ht)
  have hn : n + 1 = m := by dsimp [n]; omega
  have hNn : N ≤ n := by omega
  have hnR : (n : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hn
  have ht₀ : start n ≤ t := by
    apply NNReal.coe_le_coe.mp
    change (n : ℝ) + 1 ≤ (t : ℝ)
    rw [hnR]
    exact Nat.floor_le t.property
  have ht₁ : t ≤ start n + 1 := by
    apply NNReal.coe_le_coe.mp
    change (t : ℝ) ≤ (n : ℝ) + 1 + 1
    rw [hnR]
    exact (Nat.lt_floor_add_one (t : ℝ)).le
  let u := t - start n
  have hu : u ≤ 1 := tsub_le_iff_right.mpr (by simpa only [add_comm] using ht₁)
  have htime : start n + u = t := by rw [add_comm, tsub_add_cancel_of_le ht₀]
  have hDiff (i : Fin 3) : |B i t - B i (start n)| ≤ displacement n := by
    obtain ⟨hneg, hpos⟩ := (hN n hNn).2 i
    apply abs_le.mpr
    constructor
    · by_contra! hh
      exact hneg ⟨u, hu, by rw [htime, one_mul]; exact hh⟩
    · by_contra! hh
      exact hpos ⟨u, hu, by rw [htime, neg_one_mul]; linarith⟩
  by_contra! hNorm
  apply (hN n hNn).1
  refine mem_pi.mpr fun i _ => abs_le.mp ?_
  have hi : |B i t| ≤ (R : ℝ) := by
    have hh := PiLp.norm_apply_le (toLp 2 (fun j : Fin 3 => B j t)) i
    rw [Real.norm_eq_abs, PiLp.toLp_apply] at hh
    exact hh.trans (hNorm.le.trans hR)
  have htri : |B i (start n)| ≤ |B i t| + |B i t - B i (start n)| := by
    simpa only [sub_sub_cancel] using abs_sub (B i t) (B i t - B i (start n))
  exact htri.trans (add_le_add hi (hDiff i))

/-- The proper plane snake law on the original independent radial Wiener
lifetime and its existing conditional Gaussian label kernel. -/
theorem actual_originalPlaneSnakeProperLaw :
    ∃ μ : ProbabilityMeasure NonnegativeProperPlanePaths,
      μ.toMeasure.map (fun p => p.val.val) =
        (planeSnakeLifetimeLabelLaw
          (originalPlaneTransientLifetimeLaw actual_radialWiener_escapes)).toMeasure.map
            (fun p => (p.1.val.val, p.2)) :=
  exists_originalPlaneSnakeProperLaw actual_radialWiener_escapes

end WP.V5.Brownian.TangentCoding
