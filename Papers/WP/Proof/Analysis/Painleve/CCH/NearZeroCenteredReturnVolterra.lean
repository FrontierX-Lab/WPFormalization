import Papers.WP.Proof.Analysis.Painleve.CCH.NearZeroPredictorRootKernel

/-! The centered energy Volterra operator on the complete product of seven BCF spaces. -/
noncomputable section
namespace WP.Analysis.PainleveNearZeroReturn
open Complex Set Filter Metric MeasureTheory
open PainleveCompactReturn PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain PainleveOriginalContour
open scoped Topology NNReal

abbrev NearZeroCurve := BoundedContinuousFunction PrefixTime ℂ
abbrev NearZeroFamily := Fin 7 → NearZeroCurve

def nearZeroRealCurve (f : NearZeroFamily) (i : Fin 7) (t : ℝ) : ℂ :=
  f i (prefixProjection t)

lemma nearZeroRealCurve_continuous (f : NearZeroFamily) (i : Fin 7) :
    Continuous (nearZeroRealCurve f i) := (f i).continuous.comp prefixProjection_continuous

lemma nearZero_family_eval_norm (f : NearZeroFamily) (i : Fin 7) (t : PrefixTime) :
    ‖f i t‖ ≤ ‖f‖ := ((f i).norm_coe_le_norm t).trans (norm_le_pi_norm f i)

lemma nearZero_family_real_norm (f : NearZeroFamily) (i : Fin 7) (t : ℝ) :
    ‖nearZeroRealCurve f i t‖ ≤ ‖f‖ := nearZero_family_eval_norm f i (prefixProjection t)

lemma nearZeroRealCurve_at (f : NearZeroFamily) (i : Fin 7) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : nearZeroRealCurve f i t = f i ⟨t, ht⟩ := by
  simp only [nearZeroRealCurve, prefixProjection, projIcc_of_mem zero_le_one ht]

def nearZeroIntegralFamily (f : NearZeroFamily) : NearZeroFamily := fun i =>
  BoundedContinuousFunction.mkOfCompact ⟨fun t => longPiecePartial (nearZeroRealCurve f) i t,
    (longPiecePartial_continuous (fun j => (nearZeroRealCurve_continuous f j).continuousOn) i)
      |>.comp_continuous continuous_subtype_val (fun t : PrefixTime => t.property)⟩

lemma nearZeroIntegralFamily_apply (f : NearZeroFamily) (i : Fin 7) (t : PrefixTime) :
    nearZeroIntegralFamily f i t = longPiecePartial (nearZeroRealCurve f) i t := rfl

lemma nearZeroIntegralFamily_base (f : NearZeroFamily) :
    nearZeroIntegralFamily f 0 ⟨0, by norm_num⟩ = 0 := longPiecePartial_base _

lemma nearZeroIntegralFamily_join (f : NearZeroFamily) (i : Fin 6) :
    nearZeroIntegralFamily f i.castSucc ⟨1, by norm_num⟩ =
      nearZeroIntegralFamily f i.succ ⟨0, by norm_num⟩ := longPiecePartial_join _ i

lemma nearZeroIntegralFamily_norm (f : NearZeroFamily) : ‖nearZeroIntegralFamily f‖ ≤ 8 * ‖f‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  exact compact_partial_norm (norm_nonneg f) (fun j u _ => nearZero_family_real_norm f j u)
    i t.property

lemma nearZeroIntegralFamily_hasDerivWithinAt (f : NearZeroFamily) (i : Fin 7) (t : PrefixTime) :
    HasDerivWithinAt (fun u => nearZeroRealCurve (nearZeroIntegralFamily f) i u) (f i t)
      (Icc (0 : ℝ) 1) t := by
  have hc := nearZeroRealCurve_continuous f i
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
    (∑ j : Fin 7, if j < i then ∫ u : ℝ in (0 : ℝ)..1, nearZeroRealCurve f j u else 0)
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      nearZeroRealCurve (nearZeroIntegralFamily f) i u =
        longPiecePartial (nearZeroRealCurve f) i u := by
    rw [nearZeroRealCurve_at _ _ hu]
    rfl
  have hh := hd.hasDerivWithinAt.congr_of_mem he t.property
  simpa only [nearZeroRealCurve_at _ _ t.property] using hh


set_option maxHeartbeats 1000000 in
-- Cumulative norms use integrated singular kernels, with every finite prefix included.
lemma nearZeroIntegralFamily_weighted {s : ℂ} (hs : 0 < ‖s‖) (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (f : NearZeroFamily)
    (hf : ∀ (i : Fin 7) (t : PrefixTime), ‖f i t‖ ≤ B * nearZeroDensity k i s t) :
    ‖nearZeroIntegralFamily f‖ ≤ 2 * B * nearZeroMass k s := by
  let I (i : Fin 7) := ∫ u : ℝ in (0 : ℝ)..1, nearZeroDensity k i s u
  have hI (i : Fin 7) : 0 ≤ I i := nearZeroDensity_integral_nonneg k i hs
  have hM : 0 ≤ nearZeroMass k s := Finset.sum_nonneg fun i _ => hI i
  have hsingle (i : Fin 7) : I i ≤ nearZeroMass k s :=
    Finset.single_le_sum (fun j _ => hI j) (Finset.mem_univ i)
  have hint (i : Fin 7) (t : PrefixTime) :
      ‖∫ u : ℝ in (0 : ℝ)..(t : ℝ), nearZeroRealCurve f i u‖ ≤
        B * ∫ u : ℝ in (0 : ℝ)..(t : ℝ), nearZeroDensity k i s u := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le
      (f := nearZeroRealCurve f i) (g := fun u => B * nearZeroDensity k i s u)
      (μ := volume) t.property.1
      (Filter.Eventually.of_forall (fun u hu => by
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans t.property.2⟩
        rw [nearZeroRealCurve_at _ _ hu']
        exact hf i ⟨u, hu'⟩))
      ((continuous_const.mul (nearZeroDensity_continuous k i hs)).intervalIntegrable 0 t)
    rwa [intervalIntegral.integral_const_mul] at hh
  have hfull (i : Fin 7) :
      ‖∫ u : ℝ in (0 : ℝ)..1, nearZeroRealCurve f i u‖ ≤ B * I i := hint i ⟨1, by norm_num⟩
  have hpart (i : Fin 7) (t : PrefixTime) :
      ‖∫ u : ℝ in (0 : ℝ)..(t : ℝ), nearZeroRealCurve f i u‖ ≤ B * nearZeroMass k s := by
    have hc := nearZeroDensity_continuous k i hs
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 1)
    have htail := intervalIntegral.integral_nonneg_of_forall (μ := volume) t.property.2
      (nearZeroDensity_nonneg k i hs)
    have hInt : (∫ u : ℝ in (0 : ℝ)..(t : ℝ), nearZeroDensity k i s u) ≤ I i := by
      dsimp only [I]
      linarith
    exact (hint i t).trans (mul_le_mul_of_nonneg_left (hInt.trans (hsingle i)) hB)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  have hprev : ‖∑ j : Fin 7,
      if j < i then ∫ u : ℝ in (0 : ℝ)..1, nearZeroRealCurve f j u else 0‖ ≤
        B * nearZeroMass k s := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j : Fin 7, B * I j := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs
        · exact hfull j
        · simpa only [norm_zero] using mul_nonneg hB (hI j)
      _ = _ := by rw [← Finset.mul_sum]; rfl
  change ‖(∑ j : Fin 7,
      if j < i then ∫ u : ℝ in (0 : ℝ)..1, nearZeroRealCurve f j u else 0) +
        ∫ u : ℝ in (0 : ℝ)..(t : ℝ), nearZeroRealCurve f i u‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add hprev (hpart i t)).trans_eq (by ring))

lemma nearZeroIntegralFamily_weight_one {s : ℂ} (hs : 0 < ‖s‖) (hs1 : ‖s‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (f : NearZeroFamily)
    (hf : ∀ (i : Fin 7) (t : PrefixTime), ‖f i t‖ ≤ B * nearZeroDensity 1 i s t) :
    ‖nearZeroIntegralFamily f‖ ≤ 512 * B * (1 + Real.log (1 / ‖s‖)) := by
  apply (nearZeroIntegralFamily_weighted hs 1 hB f hf).trans
  exact (mul_le_mul_of_nonneg_left (nearZero_weighted_masses hs hs1).1 (by positivity)).trans_eq
    (by ring)

lemma nearZeroIntegralFamily_weight_three {s : ℂ} (hs : 0 < ‖s‖) (hs1 : ‖s‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (f : NearZeroFamily)
    (hf : ∀ (i : Fin 7) (t : PrefixTime), ‖f i t‖ ≤ B * nearZeroDensity 3 i s t) :
    ‖nearZeroIntegralFamily f‖ ≤ 512 * B / ‖s‖ := by
  apply (nearZeroIntegralFamily_weighted hs 3 hB f hf).trans
  exact (mul_le_mul_of_nonneg_left (nearZero_weighted_masses hs hs1).2 (by positivity)).trans_eq
    (by ring)

set_option maxHeartbeats 1000000 in
-- The full cumulative bound also permits a sum of singular and nonsingular densities.
lemma nearZeroIntegralFamily_dominated (g : Fin 7 → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) (hg0 : ∀ i u, 0 ≤ g i u)
    (f : NearZeroFamily) (hf : ∀ (i : Fin 7) (t : PrefixTime), ‖f i t‖ ≤ g i t) :
    ‖nearZeroIntegralFamily f‖ ≤ 2 * ∑ i : Fin 7, ∫ u : ℝ in (0 : ℝ)..1, g i u := by
  let I (i : Fin 7) := ∫ u : ℝ in (0 : ℝ)..1, g i u
  let M := ∑ i : Fin 7, I i
  have hI (i : Fin 7) : 0 ≤ I i := intervalIntegral.integral_nonneg_of_forall (by norm_num) (hg0 i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hI i
  have hsingle (i : Fin 7) : I i ≤ M :=
    Finset.single_le_sum (fun j _ => hI j) (Finset.mem_univ i)
  have hint (i : Fin 7) (t : PrefixTime) :
      ‖∫ u : ℝ in (0 : ℝ)..(t : ℝ), nearZeroRealCurve f i u‖ ≤
        ∫ u : ℝ in (0 : ℝ)..(t : ℝ), g i u := by
    exact intervalIntegral.norm_integral_le_of_norm_le (μ := volume) t.property.1
      (Filter.Eventually.of_forall (fun u hu => by
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans t.property.2⟩
        rw [nearZeroRealCurve_at _ _ hu']
        exact hf i ⟨u, hu'⟩)) ((hg i).intervalIntegrable 0 t)
  have hfull (i : Fin 7) :
      ‖∫ u : ℝ in (0 : ℝ)..1, nearZeroRealCurve f i u‖ ≤ I i := hint i ⟨1, by norm_num⟩
  have hpart (i : Fin 7) (t : PrefixTime) :
      ‖∫ u : ℝ in (0 : ℝ)..(t : ℝ), nearZeroRealCurve f i u‖ ≤ M := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hg i).intervalIntegrable 0 t) ((hg i).intervalIntegrable t 1)
    have htail := intervalIntegral.integral_nonneg_of_forall (μ := volume) t.property.2 (hg0 i)
    have hInt : (∫ u : ℝ in (0 : ℝ)..(t : ℝ), g i u) ≤ I i := by dsimp only [I]; linarith
    exact (hint i t).trans (hInt.trans (hsingle i))
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ 2 * M by positivity)).mpr
  intro i
  apply (BoundedContinuousFunction.norm_le (show 0 ≤ 2 * M by positivity)).mpr
  intro t
  have hprev : ‖∑ j : Fin 7,
      if j < i then ∫ u : ℝ in (0 : ℝ)..1, nearZeroRealCurve f j u else 0‖ ≤ M := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact hfull j
    · simpa only [norm_zero] using hI j
  change ‖(∑ j : Fin 7,
      if j < i then ∫ u : ℝ in (0 : ℝ)..1, nearZeroRealCurve f j u else 0) +
        ∫ u : ℝ in (0 : ℝ)..(t : ℝ), nearZeroRealCurve f i u‖ ≤ 2 * M
  exact (norm_add_le _ _).trans ((add_le_add hprev (hpart i t)).trans_eq (by ring))

lemma nearZeroMass_zero_le {s : ℂ} (_hs : 0 < ‖s‖) : nearZeroMass 0 s ≤ 210 := by
  have hI (i : Fin 7) : (∫ t : ℝ in (0 : ℝ)..1, nearZeroDensity 0 i s t) ≤ 30 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := nearZeroDensity 0 i s) (C := (30 : ℝ)) (a := (0 : ℝ)) (b := 1) (fun t _ => by
        simp only [nearZeroDensity, pow_zero, div_one, Real.norm_eq_abs, abs_norm]
        exact seven_velocity_norm i t)
    exact (le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hh)
  unfold nearZeroMass
  exact (Finset.sum_le_sum (fun i _ => hI i)).trans (by norm_num)

set_option maxHeartbeats 800000 in
-- A mixed density keeps the nonsingular transport term from acquiring a spurious second logarithm.
lemma nearZeroIntegralFamily_mixed {s : ℂ} (hs : 0 < ‖s‖) (hs1 : ‖s‖ ≤ 1)
    {B₁ B₀ : ℝ} (hB₁ : 0 ≤ B₁) (hB₀ : 0 ≤ B₀) (f : NearZeroFamily)
    (hf : ∀ (i : Fin 7) (t : PrefixTime), ‖f i t‖ ≤
      B₁ * nearZeroDensity 1 i s t + B₀ * nearZeroDensity 0 i s t) :
    ‖nearZeroIntegralFamily f‖ ≤ 512 * B₁ * (1 + Real.log (1 / ‖s‖)) + 420 * B₀ := by
  have hdom := nearZeroIntegralFamily_dominated
    (fun i u => B₁ * nearZeroDensity 1 i s u + B₀ * nearZeroDensity 0 i s u)
    (fun i => (continuous_const.mul (nearZeroDensity_continuous 1 i hs)).add
      (continuous_const.mul (nearZeroDensity_continuous 0 i hs)))
    (fun i u => add_nonneg (mul_nonneg hB₁ (nearZeroDensity_nonneg 1 i hs u))
      (mul_nonneg hB₀ (nearZeroDensity_nonneg 0 i hs u))) f hf
  have hI (i : Fin 7) :
      (∫ u : ℝ in (0 : ℝ)..1,
        B₁ * nearZeroDensity 1 i s u + B₀ * nearZeroDensity 0 i s u) =
      B₁ * (∫ u : ℝ in (0 : ℝ)..1, nearZeroDensity 1 i s u) +
      B₀ * (∫ u : ℝ in (0 : ℝ)..1, nearZeroDensity 0 i s u) := by
    rw [intervalIntegral.integral_add (μ := volume)
      (f := fun u => B₁ * nearZeroDensity 1 i s u)
      (g := fun u => B₀ * nearZeroDensity 0 i s u)
      ((continuous_const.mul (nearZeroDensity_continuous 1 i hs)).intervalIntegrable 0 1)
      ((continuous_const.mul (nearZeroDensity_continuous 0 i hs)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [hI, Finset.sum_add_distrib, ← Finset.mul_sum] at hdom
  have hm1 := (nearZero_weighted_masses hs hs1).1
  have hm0 := nearZeroMass_zero_le hs
  change ‖nearZeroIntegralFamily f‖ ≤ 2 * (B₁ * nearZeroMass 1 s + B₀ * nearZeroMass 0 s) at hdom
  nlinarith [mul_le_mul_of_nonneg_left hm1 hB₁, mul_le_mul_of_nonneg_left hm0 hB₀]


def nearZeroConstantFamily (c : ℂ) : NearZeroFamily := fun _ =>
  BoundedContinuousFunction.const PrefixTime c

def nearZeroVelocityFamily : NearZeroFamily := fun i =>
  BoundedContinuousFunction.mkOfCompact ⟨fun t => positivePieceVelocity i t,
    (seven_velocity_continuous i).comp continuous_subtype_val⟩

def nearZeroInverseFamily (f : NearZeroFamily) (hf : ∀ i t, f i t ≠ 0) : NearZeroFamily :=
  fun i => BoundedContinuousFunction.mkOfCompact
    ⟨fun t => (f i t)⁻¹, (f i).continuous.inv₀ (hf i)⟩

lemma nearZeroInverseFamily_apply (f : NearZeroFamily) (hf : ∀ i t, f i t ≠ 0)
    (i : Fin 7) (t : PrefixTime) : nearZeroInverseFamily f hf i t = (f i t)⁻¹ := rfl

lemma nearZeroIntegralFamily_sub (f g : NearZeroFamily) :
    nearZeroIntegralFamily (f - g) = nearZeroIntegralFamily f - nearZeroIntegralFamily g := by
  funext i
  apply BoundedContinuousFunction.ext
  intro t
  have h (j : Fin 7) (b : ℝ) :
      (∫ u : ℝ in (0 : ℝ)..b, nearZeroRealCurve (f - g) j u) =
      (∫ u : ℝ in (0 : ℝ)..b, nearZeroRealCurve f j u) -
      (∫ u : ℝ in (0 : ℝ)..b, nearZeroRealCurve g j u) := by
    change (∫ u : ℝ in (0 : ℝ)..b,
      nearZeroRealCurve f j u - nearZeroRealCurve g j u) = _
    exact intervalIntegral.integral_sub
      ((nearZeroRealCurve_continuous f j).intervalIntegrable 0 b)
      ((nearZeroRealCurve_continuous g j).intervalIntegrable 0 b)
  change longPiecePartial (nearZeroRealCurve (f - g)) i t =
    longPiecePartial (nearZeroRealCurve f) i t - longPiecePartial (nearZeroRealCurve g) i t
  simp only [longPiecePartial, h]
  have hsum : (∑ j : Fin 7,
      if j < i then (∫ u : ℝ in (0 : ℝ)..1, nearZeroRealCurve f j u) -
        ∫ u : ℝ in (0 : ℝ)..1, nearZeroRealCurve g j u else 0) =
      (∑ j : Fin 7, if j < i then ∫ u : ℝ in (0 : ℝ)..1, nearZeroRealCurve f j u else 0) -
      ∑ j : Fin 7, if j < i then ∫ u : ℝ in (0 : ℝ)..1, nearZeroRealCurve g j u else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [hsum]
  ring

def NearZeroFactorControl (s x : ℂ) (d : NearZeroFamily) : Prop :=
  ∀ (i : Fin 7) (t : PrefixTime),
    ‖(nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d i t) /
      nearZeroReferenceRoot i s x t ^ 2‖ ≤ nearZeroFactorRadius

def nearZeroRootFamily {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d) : NearZeroFamily := fun i =>
  BoundedContinuousFunction.mkOfCompact ⟨fun t => nearZeroMovingRoot i s x t (d i t),
    by
      have hh := (nearZeroMovingRoot_continuous hs i (nearZeroRealCurve d i)
        (nearZeroRealCurve_continuous d i).continuousOn (fun t ht => by
          rw [nearZeroRealCurve_at _ _ ht]
          exact (hd i ⟨t, ht⟩).trans nearZeroFactorRadius_small))
        |>.comp_continuous continuous_subtype_val (fun t : PrefixTime => t.property)
      apply hh.congr
      intro t
      exact congrArg (nearZeroMovingRoot i s x t) (nearZeroRealCurve_at d i t.property)⟩

lemma nearZeroRootFamily_apply {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d) (i : Fin 7) (t : PrefixTime) :
    nearZeroRootFamily hs d hd i t = nearZeroMovingRoot i s x t (d i t) := rfl

lemma nearZeroRootFamily_factor {s x : ℂ} (d : NearZeroFamily)
    (hd : NearZeroFactorControl s x d) (i : Fin 7) (t : PrefixTime) :
    ‖prefixRootFactor ((nearZeroPredictor i s x t - nearZeroReferenceParameter i s x + d i t) /
      nearZeroReferenceRoot i s x t ^ 2) - 1‖ ≤ 1 / 4 := nearZeroFactorRadius_spec (hd i t)

lemma nearZeroRootFamily_nonzero {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d) (i : Fin 7) (t : PrefixTime) :
    nearZeroRootFamily hs d hd i t ≠ 0 := by
  have hw := nearZeroWeight_pos hs.1 i (t : ℝ)
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (by positivity : 0 < nearZeroWeight i s t / 100)
    (nearZero_moving_root_bounds hs i t.property (nearZeroRootFamily_factor d hd i t)).1

lemma nearZeroRootFamily_norm_point {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d) (i : Fin 7) (t : PrefixTime) :
    ‖nearZeroRootFamily hs d hd i t‖ ≤ 40 :=
  nearZeroMovingRoot_norm_upper hs i t.property (nearZeroRootFamily_factor d hd i t)

lemma nearZeroRootFamily_inverse_point {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d) (i : Fin 7) (t : PrefixTime) :
    ‖(nearZeroRootFamily hs d hd i t)⁻¹‖ ≤ 100 / nearZeroWeight i s t := by
  have hw := nearZeroWeight_pos hs.1 i (t : ℝ)
  rw [norm_inv, nearZeroRootFamily_apply]
  have hh := one_div_le_one_div_of_le (show 0 < nearZeroWeight i s t / 100 by positivity)
    (nearZero_moving_root_bounds hs i t.property (nearZeroRootFamily_factor d hd i t)).1
  simpa only [one_div, inv_div] using hh


lemma nearZero_log_comparison {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x) :
    1 + Real.log (1 / ‖s‖) ≤ nearZeroLog ‖x‖ := by
  have hr := hs.2.2.2.1
  have hxs := hs.2.2.2.2.2.2
  have hdiv : 1 / ‖s‖ ≤ ‖x‖ := (div_le_iff₀ hs.1).mpr (by nlinarith)
  simpa only [nearZeroLog, add_comm] using
    add_le_add_left (Real.log_le_log (one_div_pos.mpr hs.1) hdiv) 1

def nearZeroPositionFamily {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d) : NearZeroFamily :=
  nearZeroConstantFamily x + nearZeroIntegralFamily
    (nearZeroVelocityFamily * nearZeroInverseFamily
      (nearZeroRootFamily hs d hd) (nearZeroRootFamily_nonzero hs d hd))

lemma nearZeroPositionFamily_displacement {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d) :
    ‖nearZeroPositionFamily hs d hd - nearZeroConstantFamily x‖ ≤
      51200 * nearZeroLog ‖x‖ := by
  have hn := nearZeroIntegralFamily_weight_one hs.1 (hs.small.trans (by norm_num))
    (B := 100) (by norm_num)
    (nearZeroVelocityFamily * nearZeroInverseFamily
      (nearZeroRootFamily hs d hd) (nearZeroRootFamily_nonzero hs d hd)) (fun i t => by
        change ‖positivePieceVelocity i t * (nearZeroRootFamily hs d hd i t)⁻¹‖ ≤ _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (nearZeroRootFamily_inverse_point hs d hd i t)
          (norm_nonneg _)).trans_eq (by unfold nearZeroDensity; ring))
  simp only [nearZeroPositionFamily, add_sub_cancel_left]
  exact hn.trans ((mul_le_mul_of_nonneg_left (nearZero_log_comparison hs) (by norm_num))
    |>.trans_eq (by ring))


lemma nearZero_family_sub_point (d e : NearZeroFamily) (i : Fin 7) (t : PrefixTime) :
    ‖d i t - e i t‖ ≤ ‖d - e‖ := nearZero_family_eval_norm (d - e) i t

lemma nearZeroPositionFamily_difference {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d e : NearZeroFamily) (hd : NearZeroFactorControl s x d) (he : NearZeroFactorControl s x e) :
    ‖nearZeroPositionFamily hs d hd - nearZeroPositionFamily hs e he‖ ≤
      512000000 * ‖d - e‖ / ‖s‖ := by
  let f := nearZeroVelocityFamily * nearZeroInverseFamily
    (nearZeroRootFamily hs d hd) (nearZeroRootFamily_nonzero hs d hd)
  let g := nearZeroVelocityFamily * nearZeroInverseFamily
    (nearZeroRootFamily hs e he) (nearZeroRootFamily_nonzero hs e he)
  have hh := nearZeroIntegralFamily_weight_three hs.1 (hs.small.trans (by norm_num))
    (B := 1000000 * ‖d - e‖) (by positivity) (f - g) (fun i t => by
      change ‖positivePieceVelocity i t * (nearZeroRootFamily hs d hd i t)⁻¹ -
        positivePieceVelocity i t * (nearZeroRootFamily hs e he i t)⁻¹‖ ≤ _
      rw [← mul_sub, norm_mul]
      have hr := nearZeroMovingRoot_inverse_difference hs i t.property
        (nearZeroRootFamily_factor d hd i t) (nearZeroRootFamily_factor e he i t)
      have hn := nearZero_family_sub_point d e i t
      have hw := nearZeroWeight_pos hs.1 i (t : ℝ)
      exact (mul_le_mul_of_nonneg_left
        (hr.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity)))
        (norm_nonneg _)).trans_eq (by unfold nearZeroDensity; ring))
  rw [nearZeroIntegralFamily_sub f g]
    at hh
  change ‖(nearZeroConstantFamily x + nearZeroIntegralFamily f) -
    (nearZeroConstantFamily x + nearZeroIntegralFamily g)‖ ≤ _
  simp only [add_sub_add_left_eq_sub]
  exact hh.trans_eq (by ring)


lemma nearZeroPositionFamily_point_bound {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d)
    (i : Fin 7) (t : PrefixTime) :
    ‖nearZeroPositionFamily hs d hd i t - x‖ ≤ 51200 * nearZeroLog ‖x‖ :=
  (nearZero_family_eval_norm (nearZeroPositionFamily hs d hd - nearZeroConstantFamily x) i t)
    |>.trans (nearZeroPositionFamily_displacement hs d hd)

lemma nearZeroPositionFamily_norm_lower {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d)
    (hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2) (i : Fin 7) (t : PrefixTime) :
    ‖x‖ / 2 ≤ ‖nearZeroPositionFamily hs d hd i t‖ := by
  have hh := nearZeroPositionFamily_point_bound hs d hd i t
  have hn := norm_sub_norm_le x (nearZeroPositionFamily hs d hd i t)
  rw [norm_sub_rev] at hn
  linarith

lemma nearZeroPositionFamily_nonzero {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d)
    (hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2) (i : Fin 7) (t : PrefixTime) :
    nearZeroPositionFamily hs d hd i t ≠ 0 := by
  have hr : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity)
    (nearZeroPositionFamily_norm_lower hs d hd hlarge i t))

lemma nearZeroPositionFamily_inverse_point {s x : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (d : NearZeroFamily)
    (hd : NearZeroFactorControl s x d) (hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2)
    (i : Fin 7) (t : PrefixTime) : ‖(nearZeroPositionFamily hs d hd i t)⁻¹‖ ≤ 2 / ‖x‖ := by
  have hr : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  rw [norm_inv]
  have hh := one_div_le_one_div_of_le (show 0 < ‖x‖ / 2 by positivity)
    (nearZeroPositionFamily_norm_lower hs d hd hlarge i t)
  simpa only [one_div, inv_div] using hh

def nearZeroStaticRootFamily {s : ℂ} (hs : s ∈ note9FullDomain) : NearZeroFamily := fun i =>
  BoundedContinuousFunction.mkOfCompact ⟨fun t => positivePieceRoot i s t,
    (seven_reference_continuousOn i hs)
      |>.comp_continuous continuous_subtype_val (fun t : PrefixTime => t.property)⟩

def nearZeroCenteredIntegrand {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d)
    (hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2) : NearZeroFamily :=
  let V := nearZeroRootFamily hs d hd
  let Y := nearZeroPositionFamily hs d hd
  let Yinv := nearZeroInverseFamily Y (nearZeroPositionFamily_nonzero hs d hd hlarge)
  nearZeroVelocityFamily *
    (nearZeroConstantFamily (-2) * V * Yinv +
      nearZeroConstantFamily (784 / 625) * Yinv ^ 4 +
      nearZeroConstantFamily (2 / x) * nearZeroStaticRootFamily hs.fullDomain)

def nearZeroCenteredOperator {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d)
    (hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2) : NearZeroFamily :=
  nearZeroIntegralFamily (nearZeroCenteredIntegrand hs d hd hlarge)

lemma nearZeroCenteredIntegrand_apply {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d)
    (hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2) (i : Fin 7) (t : PrefixTime) :
    nearZeroCenteredIntegrand hs d hd hlarge i t = positivePieceVelocity i t *
      (-2 * nearZeroRootFamily hs d hd i t / nearZeroPositionFamily hs d hd i t +
        (784 / 625) / nearZeroPositionFamily hs d hd i t ^ 4 +
        2 * positivePieceRoot i s t / x) := by
  change positivePieceVelocity i t *
    (-2 * nearZeroRootFamily hs d hd i t * (nearZeroPositionFamily hs d hd i t)⁻¹ +
      (784 / 625) * ((nearZeroPositionFamily hs d hd i t)⁻¹) ^ 4 +
      (2 / x) * positivePieceRoot i s t) = _
  simp only [div_eq_mul_inv, inv_pow]
  ring


lemma nearZeroLog_ge_one {ρ : ℝ} (hρ : 1 ≤ ρ) : 1 ≤ nearZeroLog ρ := by
  have hh := Real.log_nonneg hρ
  unfold nearZeroLog
  linarith

lemma nearZero_state_deviation {s x d : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (i : Fin 7) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hd : ‖d‖ ≤ 1 / ‖x‖) :
    ‖nearZeroPredictor i s x t + d - s‖ ≤ 9601 / ‖x‖ := by
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  have hid : nearZeroPredictor i s x t + d - s = -2 * positivePartialJ i s t / x + d := by
    unfold nearZeroPredictor
    ring
  rw [hid]
  calc
    _ ≤ ‖-2 * positivePartialJ i s t / x‖ + ‖d‖ := norm_add_le _ _
    _ ≤ 2 * (4800 : ℝ) / ‖x‖ + 1 / ‖x‖ := by
      apply add_le_add _ hd
      rw [norm_div, norm_mul]
      norm_num only [norm_neg, norm_ofNat]
      exact div_le_div_of_nonneg_right
        (by nlinarith [nearZero_partial_bound hs i ht]) hx.le
    _ = _ := by ring

lemma nearZero_root_static_deviation {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d)
    (hbudget : ‖d‖ ≤ 1 / ‖x‖) (i : Fin 7) (t : PrefixTime) :
    ‖nearZeroRootFamily hs d hd i t - positivePieceRoot i s t‖ ≤
      960100 / (‖x‖ * nearZeroWeight i s t) := by
  have hr := nearZeroMovingRoot_static_difference hs i t.property
    (nearZeroRootFamily_factor d hd i t)
  have hn := nearZero_state_deviation hs i t.property
    ((nearZero_family_eval_norm d i t).trans hbudget)
  exact hr.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by norm_num)) (nearZeroWeight_pos hs.1 i t).le)
      |>.trans_eq (by ring))

set_option maxHeartbeats 800000 in
-- Centering cancels the static root before taking norms; transport has no singular weight.
lemma nearZeroCenteredIntegrand_bound {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d)
    (hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2) (hbudget : ‖d‖ ≤ 1 / ‖x‖)
    (i : Fin 7) (t : PrefixTime) :
    ‖nearZeroCenteredIntegrand hs d hd hlarge i t‖ ≤
      (1920200 / ‖x‖ ^ 2) * nearZeroDensity 1 i s t +
      (8192000 * nearZeroLog ‖x‖ / ‖x‖ ^ 2 + 32 / ‖x‖ ^ 4) *
        nearZeroDensity 0 i s t := by
  let V := nearZeroRootFamily hs d hd i t
  let Y := nearZeroPositionFamily hs d hd i t
  let r := positivePieceRoot i s t
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  have hxn : x ≠ 0 := norm_pos_iff.mp hx
  have hYn : Y ≠ 0 := nearZeroPositionFamily_nonzero hs d hd hlarge i t
  have hw := nearZeroWeight_pos hs.1 i (t : ℝ)
  have hL : 0 ≤ nearZeroLog ‖x‖ := (nearZeroLog_ge_one hs.2.2.2.1).trans' (by norm_num)
  have hid : -2 * V / Y + (784 / 625) / Y ^ 4 + 2 * r / x =
      -2 * (V - r) / x + 2 * V * (Y - x) / (x * Y) + (784 / 625) / Y ^ 4 := by
    field_simp
    ring
  have hfirst : ‖-2 * (V - r) / x‖ ≤
      (1920200 / ‖x‖ ^ 2) / nearZeroWeight i s t := by
    rw [norm_div, norm_mul]
    norm_num only [norm_neg, norm_ofNat]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (nearZero_root_static_deviation hs d hd hbudget i t) (by norm_num)) hx.le)
      |>.trans_eq (by ring)
  have hsecond : ‖2 * V * (Y - x) / (x * Y)‖ ≤
      8192000 * nearZeroLog ‖x‖ / ‖x‖ ^ 2 := by
    rw [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_mul, norm_mul, norm_mul]
    norm_num only [norm_ofNat]
    have hhi : 2 * ‖V‖ * ‖Y - x‖ * ‖Y⁻¹‖ ≤
        2 * 40 * (51200 * nearZeroLog ‖x‖) * (2 / ‖x‖) :=
      mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (a := 2)
          (nearZeroRootFamily_norm_point hs d hd i t) (by norm_num))
          (nearZeroPositionFamily_point_bound hs d hd i t) (norm_nonneg _) (by norm_num))
        (nearZeroPositionFamily_inverse_point hs d hd hlarge i t)
        (norm_nonneg _) (by positivity)
    calc
      _ = (2 * ‖V‖ * ‖Y - x‖ * ‖Y⁻¹‖) * ‖x⁻¹‖ := by ring
      _ ≤ (2 * 40 * (51200 * nearZeroLog ‖x‖) * (2 / ‖x‖)) * ‖x⁻¹‖ :=
        mul_le_mul_of_nonneg_right hhi (norm_nonneg x⁻¹)
      _ = _ := by rw [norm_inv]; ring
  have hthird : ‖(784 / 625 : ℂ) / Y ^ 4‖ ≤ 32 / ‖x‖ ^ 4 := by
    rw [div_eq_mul_inv, ← inv_pow, norm_mul, norm_pow]
    have hconstant : ‖(784 / 625 : ℂ)‖ ≤ 2 := by norm_num
    exact (mul_le_mul hconstant (pow_le_pow_left₀ (norm_nonneg _)
      (nearZeroPositionFamily_inverse_point hs d hd hlarge i t) 4)
      (by positivity) (by norm_num)).trans_eq (by ring)
  rw [nearZeroCenteredIntegrand_apply]
  change ‖positivePieceVelocity i t *
    (-2 * V / Y + (784 / 625) / Y ^ 4 + 2 * r / x)‖ ≤ _
  rw [norm_mul, hid]
  exact (mul_le_mul_of_nonneg_left
    (norm_add₃_le.trans (add_le_add (add_le_add hfirst hsecond) hthird)) (norm_nonneg _))
      |>.trans_eq (by unfold nearZeroDensity; simp only [pow_zero, pow_one, div_one]; ring)


lemma nearZeroCenteredOperator_norm {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x)
    (d : NearZeroFamily) (hd : NearZeroFactorControl s x d)
    (hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2) (hbudget : ‖d‖ ≤ 1 / ‖x‖) :
    ‖nearZeroCenteredOperator hs d hd hlarge‖ ≤ 10000000000 * nearZeroLog ‖x‖ / ‖x‖ ^ 2 := by
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  have hL := nearZeroLog_ge_one hs.2.2.2.1
  have hh := nearZeroIntegralFamily_mixed hs.1 (hs.small.trans (by norm_num))
    (B₁ := 1920200 / ‖x‖ ^ 2)
    (B₀ := 8192000 * nearZeroLog ‖x‖ / ‖x‖ ^ 2 + 32 / ‖x‖ ^ 4)
    (by positivity) (by positivity)
    (nearZeroCenteredIntegrand hs d hd hlarge) (nearZeroCenteredIntegrand_bound hs d hd hlarge
      hbudget)
  have hh' := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (nearZero_log_comparison hs)
      (show 0 ≤ 512 * (1920200 / ‖x‖ ^ 2) by positivity)) (le_refl _))
  change ‖nearZeroIntegralFamily _‖ ≤ _
  apply hh'.trans
  have hp : 1 / ‖x‖ ^ 4 ≤ nearZeroLog ‖x‖ / ‖x‖ ^ 2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hr2 : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ hs.2.2.2.1
    nlinarith [mul_le_mul_of_nonneg_right hL (show 0 ≤ ‖x‖ ^ 4 by positivity)]
  calc
    _ = 4423782400 * (nearZeroLog ‖x‖ / ‖x‖ ^ 2) + 13440 * (1 / ‖x‖ ^ 4) := by ring
    _ ≤ 4423795840 * (nearZeroLog ‖x‖ / ‖x‖ ^ 2) := by nlinarith
    _ ≤ 10000000000 * (nearZeroLog ‖x‖ / ‖x‖ ^ 2) := by gcongr; norm_num
    _ = _ := by ring

lemma nearZero_fourth_difference {a b : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖a ^ 4 - b ^ 4‖ ≤ 4 * R ^ 3 * ‖a - b‖ := by
  have hid : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
  have hp : ‖a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3‖ ≤ 4 * R ^ 3 := by
    apply norm_add₄_le.trans
    simp only [norm_pow, norm_mul]
    calc
      _ ≤ R ^ 3 + R ^ 2 * R + R * R ^ 2 + R ^ 3 := by gcongr
      _ = _ := by ring
  rw [hid, norm_mul]
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (by ring)

lemma nearZeroPositionFamily_inverse_difference {s x : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (d e : NearZeroFamily)
    (hd : NearZeroFactorControl s x d) (he : NearZeroFactorControl s x e)
    (hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2) (i : Fin 7) (t : PrefixTime) :
    ‖(nearZeroPositionFamily hs d hd i t)⁻¹ - (nearZeroPositionFamily hs e he i t)⁻¹‖ ≤
      2048000000 * ‖d - e‖ / (‖x‖ ^ 2 * ‖s‖) := by
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  have hh := compact_reciprocal_difference hx
    (nearZeroPositionFamily_norm_lower hs d hd hlarge i t)
    (nearZeroPositionFamily_norm_lower hs e he hlarge i t)
  have hn := (nearZero_family_sub_point
    (nearZeroPositionFamily hs d hd) (nearZeroPositionFamily hs e he) i t).trans
      (nearZeroPositionFamily_difference hs d e hd he)
  exact hh.trans ((mul_le_mul_of_nonneg_left hn (show 0 ≤ 4 / ‖x‖ ^ 2 by positivity))
    |>.trans_eq (by ring))


set_option maxHeartbeats 800000 in
-- This is a pointwise algebraic estimate, with both actual positions kept in the quotient.
lemma nearZero_energy_field_difference {ρ : ℝ} (hρ : 1 ≤ ρ) {V U Y Z : ℂ}
    (hU : ‖U‖ ≤ 40) (hY : ‖Y⁻¹‖ ≤ 2 / ρ) (hZ : ‖Z⁻¹‖ ≤ 2 / ρ) :
    ‖(-2 * V / Y + (784 / 625) / Y ^ 4) -
      (-2 * U / Z + (784 / 625) / Z ^ 4)‖ ≤
      (4 / ρ) * ‖V - U‖ + 144 * ‖Y⁻¹ - Z⁻¹‖ := by
  have hρp : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ
  have hid : (-2 * V / Y + (784 / 625) / Y ^ 4) -
      (-2 * U / Z + (784 / 625) / Z ^ 4) =
      -2 * (V - U) * Y⁻¹ + -2 * U * (Y⁻¹ - Z⁻¹) +
        (784 / 625) * ((Y⁻¹) ^ 4 - (Z⁻¹) ^ 4) := by
    simp only [div_eq_mul_inv, inv_pow]
    ring
  have h₁ : ‖-2 * (V - U) * Y⁻¹‖ ≤ (4 / ρ) * ‖V - U‖ := by
    simp only [norm_mul, norm_neg, norm_ofNat]
    exact (mul_le_mul_of_nonneg_left hY (show 0 ≤ 2 * ‖V - U‖ by positivity))
      |>.trans_eq (by ring)
  have h₂ : ‖-2 * U * (Y⁻¹ - Z⁻¹)‖ ≤ 80 * ‖Y⁻¹ - Z⁻¹‖ := by
    simp only [norm_mul, norm_neg, norm_ofNat]
    exact mul_le_mul_of_nonneg_right (by nlinarith : 2 * ‖U‖ ≤ 80) (norm_nonneg _)
  have h₃ : ‖(784 / 625 : ℂ) * ((Y⁻¹) ^ 4 - (Z⁻¹) ^ 4)‖ ≤
      64 * ‖Y⁻¹ - Z⁻¹‖ := by
    rw [norm_mul]
    have hc : ‖(784 / 625 : ℂ)‖ ≤ 2 := by norm_num
    have hpow : 4 * (2 / ρ) ^ 3 ≤ 32 := by
      have hq : 2 / ρ ≤ 2 := (div_le_iff₀ hρp).mpr (by linarith)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 3)
        (show (0 : ℝ) ≤ 4 by norm_num)).trans_eq (by norm_num)
    have hh := nearZero_fourth_difference (show 0 ≤ 2 / ρ by positivity) hY hZ
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    exact (mul_le_mul hc hh' (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [hid]
  exact norm_add₃_le.trans ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring))

set_option maxHeartbeats 1000000 in
-- The singular derivative integrates as 1/|s|; rho*|s|>1 is the only lower scale input.
lemma nearZeroCenteredIntegrand_difference {s x : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (d e : NearZeroFamily)
    (hd : NearZeroFactorControl s x d) (he : NearZeroFactorControl s x e)
    (hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2) (i : Fin 7) (t : PrefixTime) :
    ‖nearZeroCenteredIntegrand hs d hd hlarge i t -
      nearZeroCenteredIntegrand hs e he hlarge i t‖ ≤
      (400 * ‖d - e‖ / ‖x‖) * nearZeroDensity 1 i s t +
      (300000000000 * ‖d - e‖ / (‖x‖ ^ 2 * ‖s‖)) * nearZeroDensity 0 i s t := by
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  have hw := nearZeroWeight_pos hs.1 i (t : ℝ)
  have hr := nearZeroMovingRoot_difference hs i t.property
    (nearZeroRootFamily_factor d hd i t) (nearZeroRootFamily_factor e he i t)
  have hr' : ‖nearZeroRootFamily hs d hd i t - nearZeroRootFamily hs e he i t‖ ≤
      100 * ‖d - e‖ / nearZeroWeight i s t :=
    hr.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (nearZero_family_sub_point d e i t)
        (show (0 : ℝ) ≤ 100 by norm_num)) hw.le)
  have hf := nearZero_energy_field_difference (V := nearZeroRootFamily hs d hd i t)
    hs.2.2.2.1
    (nearZeroRootFamily_norm_point hs e he i t)
    (nearZeroPositionFamily_inverse_point hs d hd hlarge i t)
    (nearZeroPositionFamily_inverse_point hs e he hlarge i t)
  have hf' := hf.trans (add_le_add
    (mul_le_mul_of_nonneg_left hr' (show 0 ≤ 4 / ‖x‖ by positivity))
    (mul_le_mul_of_nonneg_left
      (nearZeroPositionFamily_inverse_difference hs d e hd he hlarge i t)
      (show (0 : ℝ) ≤ 144 by norm_num)))
  rw [nearZeroCenteredIntegrand_apply, nearZeroCenteredIntegrand_apply, ← mul_sub,
    add_sub_add_right_eq_sub, norm_mul]
  apply (mul_le_mul_of_nonneg_left hf' (norm_nonneg _)).trans
  have hnum : 144 * (2048000000 * ‖d - e‖ / (‖x‖ ^ 2 * ‖s‖)) ≤
      300000000000 * ‖d - e‖ / (‖x‖ ^ 2 * ‖s‖) := by
    calc
      _ = (144 * 2048000000 * ‖d - e‖) / (‖x‖ ^ 2 * ‖s‖) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (d - e)])
        (by positivity)
  calc
    _ ≤ ‖positivePieceVelocity i t‖ *
        ((4 / ‖x‖) * (100 * ‖d - e‖ / nearZeroWeight i s t) +
          300000000000 * ‖d - e‖ / (‖x‖ ^ 2 * ‖s‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hnum) (norm_nonneg _)
    _ = _ := by unfold nearZeroDensity; simp only [pow_zero, pow_one, div_one]; ring

set_option maxHeartbeats 1000000 in
-- The operator contracts at a uniform rate O(log(rho)/rho), with no upper bound on rho*|s|.
lemma nearZeroCenteredOperator_difference {s x : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (d e : NearZeroFamily)
    (hd : NearZeroFactorControl s x d) (he : NearZeroFactorControl s x e)
    (hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2) :
    ‖nearZeroCenteredOperator hs d hd hlarge - nearZeroCenteredOperator hs e he hlarge‖ ≤
      (200000000000000 * nearZeroLog ‖x‖ / ‖x‖) * ‖d - e‖ := by
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  have hspos := hs.1
  have hL := nearZeroLog_ge_one hs.2.2.2.1
  have hxs := hs.2.2.2.2.2.2
  have hh := nearZeroIntegralFamily_mixed hs.1 (hs.small.trans (by norm_num))
    (B₁ := 400 * ‖d - e‖ / ‖x‖)
    (B₀ := 300000000000 * ‖d - e‖ / (‖x‖ ^ 2 * ‖s‖))
    (by positivity) (by positivity)
    (nearZeroCenteredIntegrand hs d hd hlarge - nearZeroCenteredIntegrand hs e he hlarge)
    (nearZeroCenteredIntegrand_difference hs d e hd he hlarge)
  rw [nearZeroIntegralFamily_sub] at hh
  have hh' := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (nearZero_log_comparison hs)
      (show 0 ≤ 512 * (400 * ‖d - e‖ / ‖x‖) by positivity)) (le_refl _))
  apply hh'.trans
  have hp : ‖d - e‖ / (‖x‖ ^ 2 * ‖s‖) ≤ ‖d - e‖ / ‖x‖ := by
    apply div_le_div_of_nonneg_left (norm_nonneg _) hx
    nlinarith [mul_le_mul_of_nonneg_left hxs.le hx.le]
  have hL' : ‖d - e‖ / ‖x‖ ≤ nearZeroLog ‖x‖ * ‖d - e‖ / ‖x‖ := by
    calc
      _ = 1 * (‖d - e‖ / ‖x‖) := by ring
      _ ≤ nearZeroLog ‖x‖ * (‖d - e‖ / ‖x‖) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by ring
  calc
    _ = 204800 * (nearZeroLog ‖x‖ * ‖d - e‖ / ‖x‖) +
        126000000000000 * (‖d - e‖ / (‖x‖ ^ 2 * ‖s‖)) := by ring
    _ ≤ 204800 * (nearZeroLog ‖x‖ * ‖d - e‖ / ‖x‖) +
        126000000000000 * (‖d - e‖ / ‖x‖) := by gcongr
    _ ≤ 126000000204800 * (nearZeroLog ‖x‖ * ‖d - e‖ / ‖x‖) := by nlinarith
    _ ≤ 200000000000000 * (nearZeroLog ‖x‖ * ‖d - e‖ / ‖x‖) := by gcongr; norm_num
    _ = _ := by ring


def nearZeroEnergyConstant : ℝ := 1000000000000000

def nearZeroEnergyRadius (ρ : ℝ) : ℝ := nearZeroEnergyConstant * nearZeroLog ρ / ρ ^ 2

lemma exists_nearZero_operator_threshold : ∃ T : ℝ, 0 < T ∧ ∀ ρ : ℝ, T ≤ ρ →
    1 ≤ ρ ∧ nearZeroEnergyConstant * nearZeroLog ρ / ρ ≤ 1 ∧
    51200 * nearZeroLog ρ ≤ ρ / 4 ∧
    200000000000000 * nearZeroLog ρ / ρ ≤ 1 / 2 := by
  have ht (C : ℝ) : Tendsto (fun ρ : ℝ => C * nearZeroLog ρ / ρ) atTop (𝓝 0) := by
    convert nearZeroLog_div_tendsto.const_mul C using 1
    · funext ρ
      ring
    · simp
  have he := (ht nearZeroEnergyConstant).eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hp := (ht 51200).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)
  have hl := (ht 200000000000000).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (he.and (hp.and hl))
  refine ⟨max T 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro ρ hρ
  have hr : 1 ≤ ρ := (le_max_right _ _).trans hρ
  have hrp : 0 < ρ := lt_of_lt_of_le (by norm_num) hr
  obtain ⟨he', hp', hl'⟩ := hT ρ ((le_max_left _ _).trans hρ)
  exact ⟨hr, he', by nlinarith [(div_le_iff₀ hrp).mp hp'], hl'⟩

/-- This is the output of the closed-ball contraction below, not a required trajectory. -/
structure NearZeroVolterraData (s x : ℂ) (hs : NearZeroInitial nearZeroRadius s x) where
  correction : NearZeroFamily
  correction_bound : ‖correction‖ ≤ nearZeroEnergyRadius ‖x‖
  factor_control : NearZeroFactorControl s x correction
  position_large : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2
  fixed_point : nearZeroCenteredOperator hs correction factor_control position_large = correction
  correction_small : ‖correction‖ ≤ 1 / ‖x‖
  position_quarter : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 4

set_option maxHeartbeats 1000000 in
-- The complete product of seven BCF spaces is restricted to its actual closed error ball.
theorem exists_nearZero_volterra_data : ∃ T : ℝ, 0 < T ∧ ∀ s x : ℂ,
    ∀ hs : NearZeroInitial nearZeroRadius s x, T ≤ ‖x‖ →
      Nonempty (NearZeroVolterraData s x hs) := by
  obtain ⟨T₁, hT₁, hroot⟩ := exists_nearZero_root_kernel nearZeroEnergyConstant
    (by norm_num [nearZeroEnergyConstant])
  obtain ⟨T₂, hT₂, hbudget⟩ := exists_nearZero_operator_threshold
  refine ⟨max T₁ T₂, lt_of_lt_of_le hT₁ (le_max_left _ _), ?_⟩
  intro s x hs hx
  obtain ⟨hr, he, hp, hl⟩ := hbudget ‖x‖ ((le_max_right _ _).trans hx)
  have hrp : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hr
  have hL : 0 ≤ nearZeroLog ‖x‖ := (nearZeroLog_ge_one hr).trans' (by norm_num)
  have hR : 0 ≤ nearZeroEnergyRadius ‖x‖ := by
    unfold nearZeroEnergyRadius nearZeroEnergyConstant
    positivity
  have hlarge : 51200 * nearZeroLog ‖x‖ ≤ ‖x‖ / 2 := hp.trans (by linarith)
  let S := closedBall (0 : NearZeroFamily) (nearZeroEnergyRadius ‖x‖)
  have hnorm (d : S) : ‖(d : NearZeroFamily)‖ ≤ nearZeroEnergyRadius ‖x‖ := by
    simpa only [S, mem_closedBall, dist_zero_right] using d.property
  have hsmall (d : S) : ‖(d : NearZeroFamily)‖ ≤ 1 / ‖x‖ := by
    apply (hnorm d).trans
    calc
      _ = (nearZeroEnergyConstant * nearZeroLog ‖x‖ / ‖x‖) / ‖x‖ := by
        unfold nearZeroEnergyRadius
        ring
      _ ≤ 1 / ‖x‖ := div_le_div_of_nonneg_right he hrp.le
  have hcontrol (d : S) : NearZeroFactorControl s x d := by
    intro i t
    exact (hroot s x hs ((le_max_left _ _).trans hx) i t t.property (d.val i t)
      ((nearZero_family_eval_norm d.val i t).trans (hnorm d))).1
  let Q : S → S := fun d => ⟨nearZeroCenteredOperator hs d (hcontrol d) hlarge, by
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    apply (nearZeroCenteredOperator_norm hs d (hcontrol d) hlarge (hsmall d)).trans
    unfold nearZeroEnergyRadius nearZeroEnergyConstant
    gcongr
    norm_num⟩
  have hQ : ContractingWith (1 / 2 : ℝ≥0) Q := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro d e
    change dist (nearZeroCenteredOperator hs d (hcontrol d) hlarge)
      (nearZeroCenteredOperator hs e (hcontrol e) hlarge) ≤
        (1 / 2 : ℝ≥0) * dist (d : NearZeroFamily) e
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact (nearZeroCenteredOperator_difference hs d e (hcontrol d) (hcontrol e) hlarge).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  let : Nonempty S := ⟨⟨0, mem_closedBall_self hR⟩⟩
  let : CompleteSpace S := isClosed_closedBall.isComplete.completeSpace_coe
  let d : S := hQ.fixedPoint Q
  refine ⟨⟨d, hnorm d, hcontrol d, hlarge, ?_, hsmall d, hp⟩⟩
  exact congrArg Subtype.val hQ.fixedPoint_isFixedPt


lemma nearZeroIntegralFamily_compare (f : NearZeroFamily) (g : Fin 7 → ℝ → ℂ)
    (hfg : ∀ (i : Fin 7) (t : PrefixTime), f i t = g i t)
    (i : Fin 7) (t : PrefixTime) :
    nearZeroIntegralFamily f i t = longPiecePartial g i t := by
  have hI (j : Fin 7) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
      (∫ u : ℝ in (0 : ℝ)..b, nearZeroRealCurve f j u) = ∫ u : ℝ in (0 : ℝ)..b, g j u := by
    apply intervalIntegral.integral_congr
    intro u hu
    have huI : u ∈ Icc (0 : ℝ) b := by simpa only [uIcc_of_le hb.1] using hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨huI.1, huI.2.trans hb.2⟩
    rw [nearZeroRealCurve_at f j hu']
    exact hfg j ⟨u, hu'⟩
  change longPiecePartial (nearZeroRealCurve f) i t = _
  unfold longPiecePartial
  rw [hI i t.property]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs
  · exact hI j (by norm_num)
  · rfl

def nearZeroPredictorFamily {s x : ℂ} (hs : NearZeroInitial nearZeroRadius s x) :
    NearZeroFamily := fun i => BoundedContinuousFunction.mkOfCompact
  ⟨fun t => nearZeroPredictor i s x t, by
    have hh : ContinuousOn (nearZeroPredictor i s x) (Icc (0 : ℝ) 1) :=
      continuousOn_const.sub ((continuousOn_const.mul
        (positivePartialJ_continuousOn i hs.fullDomain)).div_const x)
    exact hh.comp_continuous continuous_subtype_val (fun t : PrefixTime => t.property)⟩

def NearZeroVolterraData.root {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) : NearZeroFamily :=
  nearZeroRootFamily hs q.correction q.factor_control

def NearZeroVolterraData.position {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) : NearZeroFamily :=
  nearZeroPositionFamily hs q.correction q.factor_control

def NearZeroVolterraData.energy {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) : NearZeroFamily := nearZeroPredictorFamily hs + q.correction

lemma NearZeroVolterraData.energy_apply {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) (i : Fin 7) (t : PrefixTime) :
    q.energy i t = nearZeroPredictor i s x t + q.correction i t := rfl

lemma NearZeroVolterraData.correction_base {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) : q.correction 0 ⟨0, by norm_num⟩ = 0 := by
  rw [← q.fixed_point]
  exact nearZeroIntegralFamily_base _

lemma NearZeroVolterraData.correction_join {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) (i : Fin 6) :
    q.correction i.castSucc ⟨1, by norm_num⟩ = q.correction i.succ ⟨0, by norm_num⟩ := by
  rw [← q.fixed_point]
  exact nearZeroIntegralFamily_join _ i

lemma NearZeroVolterraData.position_base {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) : q.position 0 ⟨0, by norm_num⟩ = x := by
  change x + nearZeroIntegralFamily _ 0 ⟨0, by norm_num⟩ = x
  rw [nearZeroIntegralFamily_base, add_zero]

lemma NearZeroVolterraData.position_join {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) (i : Fin 6) :
    q.position i.castSucc ⟨1, by norm_num⟩ = q.position i.succ ⟨0, by norm_num⟩ := by
  change x + nearZeroIntegralFamily _ i.castSucc ⟨1, by norm_num⟩ =
    x + nearZeroIntegralFamily _ i.succ ⟨0, by norm_num⟩
  rw [nearZeroIntegralFamily_join]

lemma NearZeroVolterraData.energy_base {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) : q.energy 0 ⟨0, by norm_num⟩ = s := by
  rw [q.energy_apply, nearZeroPredictor, positivePartialJ_base, q.correction_base]
  ring

lemma NearZeroVolterraData.energy_join {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) (i : Fin 6) :
    q.energy i.castSucc ⟨1, by norm_num⟩ = q.energy i.succ ⟨0, by norm_num⟩ := by
  rw [q.energy_apply, q.energy_apply, nearZeroPredictor, nearZeroPredictor,
    positivePartialJ_join, q.correction_join]

lemma NearZeroVolterraData.energy_83 {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) (i : Fin 7) (t : PrefixTime) :
    ‖q.energy i t - (s - 2 * positivePartialJ i s t / x)‖ ≤
      nearZeroEnergyConstant * nearZeroLog ‖x‖ / ‖x‖ ^ 2 := by
  rw [q.energy_apply, nearZeroPredictor, add_sub_cancel_left]
  exact (nearZero_family_eval_norm q.correction i t).trans q.correction_bound


lemma nearZeroPartialJ_hasDerivWithinAt {s x : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (i : Fin 7) (t : PrefixTime) :
    HasDerivWithinAt (positivePartialJ i s) (positivePieceVelocity i t * positivePieceRoot i s t)
      (Icc (0 : ℝ) 1) t := by
  let f := nearZeroVelocityFamily * nearZeroStaticRootFamily hs.fullDomain
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      positivePartialJ i s u = nearZeroRealCurve (nearZeroIntegralFamily f) i u := by
    rw [nearZeroRealCurve_at _ _ hu]
    exact (nearZeroIntegralFamily_compare f
      (fun j v => positivePieceRoot j s v * positivePieceVelocity j v)
      (fun j v => by change positivePieceVelocity j v * positivePieceRoot j s v = _; ring)
      i ⟨u, hu⟩).symm
  exact (nearZeroIntegralFamily_hasDerivWithinAt f i t).congr_of_mem he t.property

lemma NearZeroVolterraData.position_hasDerivWithinAt {s x : ℂ}
    {hs : NearZeroInitial nearZeroRadius s x} (q : NearZeroVolterraData s x hs)
    (i : Fin 7) (t : PrefixTime) :
    HasDerivWithinAt (nearZeroRealCurve q.position i)
      (positivePieceVelocity i t / q.root i t) (Icc (0 : ℝ) 1) t := by
  have hh := (nearZeroIntegralFamily_hasDerivWithinAt
    (nearZeroVelocityFamily * nearZeroInverseFamily
      (nearZeroRootFamily hs q.correction q.factor_control)
      (nearZeroRootFamily_nonzero hs q.correction q.factor_control)) i t).const_add x
  exact hh

lemma NearZeroVolterraData.correction_hasDerivWithinAt {s x : ℂ}
    {hs : NearZeroInitial nearZeroRadius s x} (q : NearZeroVolterraData s x hs)
    (i : Fin 7) (t : PrefixTime) :
    HasDerivWithinAt (nearZeroRealCurve q.correction i)
      (nearZeroCenteredIntegrand hs q.correction q.factor_control q.position_large i t)
      (Icc (0 : ℝ) 1) t := by
  have hh := nearZeroIntegralFamily_hasDerivWithinAt
    (nearZeroCenteredIntegrand hs q.correction q.factor_control q.position_large) i t
  change HasDerivWithinAt (nearZeroRealCurve (nearZeroCenteredOperator hs q.correction
    q.factor_control q.position_large) i) _ _ _ at hh
  rwa [q.fixed_point] at hh

lemma NearZeroVolterraData.energy_hasDerivWithinAt {s x : ℂ}
    {hs : NearZeroInitial nearZeroRadius s x} (q : NearZeroVolterraData s x hs)
    (i : Fin 7) (t : PrefixTime) :
    HasDerivWithinAt (nearZeroRealCurve q.energy i)
      (positivePieceVelocity i t * (-2 * q.root i t / q.position i t +
        (784 / 625 : ℂ) / q.position i t ^ 4)) (Icc (0 : ℝ) 1) t := by
  have hp := (((nearZeroPartialJ_hasDerivWithinAt hs i t).const_mul 2).div_const x).const_sub s
  have hh := hp.add (q.correction_hasDerivWithinAt i t)
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      nearZeroRealCurve q.energy i u =
        (s - 2 * positivePartialJ i s u / x) + nearZeroRealCurve q.correction i u := by
    rw [nearZeroRealCurve_at _ _ hu, q.energy_apply, nearZeroPredictor,
      nearZeroRealCurve_at _ _ hu]
  have hh' := hh.congr_of_mem he t.property
  convert hh' using 1
  rw [nearZeroCenteredIntegrand_apply]
  change positivePieceVelocity i t * (-2 * q.root i t / q.position i t +
    (784 / 625 : ℂ) / q.position i t ^ 4) =
    -(2 * (positivePieceVelocity i t * positivePieceRoot i s t) / x) +
      positivePieceVelocity i t * (-2 * q.root i t / q.position i t +
        (784 / 625 : ℂ) / q.position i t ^ 4 + 2 * positivePieceRoot i s t / x)
  ring

lemma NearZeroVolterraData.root_square {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) (i : Fin 7) (t : PrefixTime) :
    q.root i t ^ 2 = nativeCubic (positivePieceCoordinate i t) (q.energy i t) :=
  nearZeroMovingRoot_square hs i t.property (q.correction i t)


lemma nearZeroRootFamily_inverse_static_difference {s x : ℂ}
    (hs : NearZeroInitial nearZeroRadius s x) (d : NearZeroFamily)
    (hd : NearZeroFactorControl s x d) (hbudget : ‖d‖ ≤ 1 / ‖x‖)
    (i : Fin 7) (t : PrefixTime) :
    ‖(nearZeroRootFamily hs d hd i t)⁻¹ - (positivePieceRoot i s t)⁻¹‖ ≤
      3840400000 / (‖x‖ * nearZeroWeight i s t ^ 3) := by
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  have hw := nearZeroWeight_pos hs.1 i (t : ℝ)
  have hlo := (nearZero_moving_root_bounds hs i t.property
    (nearZeroRootFamily_factor d hd i t)).1
  have hrlo := (nearZero_static_root_bounds hs i t.property).1
  have hprod : nearZeroWeight i s t ^ 2 / 4000 ≤
      ‖nearZeroRootFamily hs d hd i t‖ * ‖positivePieceRoot i s t‖ := by
    exact (mul_le_mul hlo hrlo (by positivity) (norm_nonneg _)) |>.trans' (le_of_eq (by ring))
  rw [reciprocal_norm_difference (nearZeroRootFamily_nonzero hs d hd i t)
    (positivePieceRoot_ne_zero i hs.fullDomain t.property)]
  calc
    _ ≤ (960100 / (‖x‖ * nearZeroWeight i s t)) /
        (nearZeroWeight i s t ^ 2 / 4000) :=
      (div_le_div_of_nonneg_right (nearZero_root_static_deviation hs d hd hbudget i t)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod)
    _ = _ := by field_simp; ring

set_option maxHeartbeats 800000 in
-- The original reciprocal partial period is retained, giving the genuine (90) scale.
lemma NearZeroVolterraData.time_90 {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) (i : Fin 7) (t : PrefixTime) :
    ‖q.position i t - x - positivePartialL i s t‖ ≤ 2000000000000 / (‖x‖ * ‖s‖) := by
  have hx : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  let f := nearZeroVelocityFamily * nearZeroInverseFamily q.root
    (nearZeroRootFamily_nonzero hs q.correction q.factor_control)
  let g := nearZeroVelocityFamily * nearZeroInverseFamily
    (nearZeroStaticRootFamily hs.fullDomain)
    (fun j u => positivePieceRoot_ne_zero j hs.fullDomain u.property)
  have hh := nearZeroIntegralFamily_weight_three hs.1 (hs.small.trans (by norm_num))
    (B := 3840400000 / ‖x‖) (by positivity) (f - g) (fun j u => by
      change ‖positivePieceVelocity j u * (q.root j u)⁻¹ -
        positivePieceVelocity j u * (positivePieceRoot j s u)⁻¹‖ ≤ _
      rw [← mul_sub, norm_mul]
      exact (mul_le_mul_of_nonneg_left
        (nearZeroRootFamily_inverse_static_difference hs q.correction q.factor_control
          q.correction_small j u) (norm_nonneg _))
          |>.trans_eq (by unfold nearZeroDensity; ring))
  have hL : nearZeroIntegralFamily g i t = positivePartialL i s t := by
    apply nearZeroIntegralFamily_compare g
      (fun j u => positivePieceVelocity j u / positivePieceRoot j s u)
    intro j u
    rfl
  have hid : q.position i t - x - positivePartialL i s t =
      nearZeroIntegralFamily (f - g) i t := by
    rw [nearZeroIntegralFamily_sub]
    change (x + nearZeroIntegralFamily f i t) - x - positivePartialL i s t =
      nearZeroIntegralFamily f i t - nearZeroIntegralFamily g i t
    rw [hL]
    ring
  rw [hid]
  apply (nearZero_family_eval_norm _ i t).trans (hh.trans ?_)
  calc
    _ = 1966284800000 / (‖x‖ * ‖s‖) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end WP.Analysis.PainleveNearZeroReturn
