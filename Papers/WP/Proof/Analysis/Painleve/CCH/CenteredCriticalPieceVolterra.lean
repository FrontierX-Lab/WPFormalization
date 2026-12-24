import Papers.WP.Proof.Analysis.Painleve.CCH.CriticalWeightedRootKernel
import Papers.WP.Proof.Analysis.Painleve.CCH.UniformScaledPrefixField

/-! The centered critical Volterra field. The time and energy coordinates
are scaled separately; compression will be proved for its integral operator. -/
noncomputable section
namespace WP.Analysis.PainleveCriticalSegment
open Complex Set Filter Metric MeasureTheory
open PainlevePositivePrefix PainleveNativeElliptic
open scoped Topology NNReal

lemma critical_shift_lower {x A : ℂ} (hA : ‖A‖ ≤ ‖x‖ / 2) :
    ‖x‖ / 2 ≤ ‖x + A‖ := by
  have hh := norm_sub_norm_le x (-A)
  rw [norm_neg, sub_neg_eq_add] at hh
  linarith

lemma critical_shift_inverse_bound {x A : ℂ} (hx : 0 < ‖x‖) (hA : ‖A‖ ≤ ‖x‖ / 2) :
    ‖(x + A)⁻¹‖ ≤ 2 / ‖x‖ := by
  have hd := critical_shift_lower hA
  have hdp : 0 < ‖x + A‖ := by linarith
  rw [norm_inv]
  calc
    _ ≤ (‖x‖ / 2)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hd
    _ = _ := by field_simp

lemma critical_shift_inverse_difference {x A B : ℂ} (hx : 0 < ‖x‖)
    (hA : ‖A‖ ≤ ‖x‖ / 2) (hB : ‖B‖ ≤ ‖x‖ / 2) :
    ‖(x + A)⁻¹ - (x + B)⁻¹‖ ≤ 4 * ‖A - B‖ / ‖x‖ ^ 2 := by
  have hdA := critical_shift_lower hA
  have hdB := critical_shift_lower hB
  have hnA : x + A ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnB : x + B ≠ 0 := norm_pos_iff.mp (by linarith)
  have hp : ‖x‖ ^ 2 / 4 ≤ ‖x + A‖ * ‖x + B‖ := by
    nlinarith [mul_le_mul hdA hdB (by positivity) (norm_nonneg (x + A))]
  rw [reciprocal_norm_difference hnA hnB, add_sub_add_left_eq_sub]
  calc
    _ ≤ ‖A - B‖ / (‖x‖ ^ 2 / 4) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hp
    _ = _ := by field_simp

lemma critical_shift_four_inverse_difference {x A B : ℂ} (hx : 0 < ‖x‖)
    (hA : ‖A‖ ≤ ‖x‖ / 2) (hB : ‖B‖ ≤ ‖x‖ / 2) :
    ‖((x + A)⁻¹) ^ 4 - ((x + B)⁻¹) ^ 4‖ ≤ 128 * ‖A - B‖ / ‖x‖ ^ 5 := by
  calc
    _ ≤ 4 * (2 / ‖x‖) ^ 3 * ‖(x + A)⁻¹ - (x + B)⁻¹‖ :=
      norm_pow_four_sub_le (by positivity) (critical_shift_inverse_bound hx hA)
        (critical_shift_inverse_bound hx hB)
    _ ≤ 4 * (2 / ‖x‖) ^ 3 * (4 * ‖A - B‖ / ‖x‖ ^ 2) := by
      gcongr
      exact critical_shift_inverse_difference hx hA hB
    _ = _ := by field_simp; ring

lemma critical_zero_root_weight_upper {ε t : ℝ} (hε : 0 < ε)
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖criticalReferenceRoot 0 t‖ ≤ 2 * criticalWeight ε t := by
  have hs : ‖criticalReferenceRoot 0 t‖ ^ 2 = ‖nativeCubic (criticalCoordinate t) 0‖ := by
    rw [← criticalReferenceRoot_square, norm_pow]
  have hw := criticalWeight_sq (t := t) hε
  nlinarith [criticalRadicand_norm_upper ht, norm_nonneg (criticalReferenceRoot 0 t),
    criticalWeight_pos (t := t) hε, sq_nonneg ‖criticalCoordinate t‖]

def criticalPhysicalField (x σ : ℂ) (g : ℝ → ℂ) (t : ℝ) (AE : PrefixState) : PrefixState :=
  ![criticalVelocity / criticalAnchoredRoot σ t (g t + AE 1),
    criticalVelocity * (-2 * (criticalAnchoredRoot σ t (g t + AE 1) / (x + AE 0) -
      criticalReferenceRoot 0 t / x) + (784 / 625 : ℂ) / (x + AE 0) ^ 4)]

/-- The inverse-root peak is controlled in the correct weight, not by a
uniform noncritical constant. Dynamic energy is sigma+g+E. -/
lemma criticalPhysicalField_time_bound {x σ : ℂ} (g : ℝ → ℂ) (AE : PrefixState)
    (hσ : 0 < ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : ‖prefixRootFactor ((g t + AE 1) / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖criticalPhysicalField x σ g t AE 0‖ ≤ 4 * criticalSpeed / criticalWeight ‖σ‖ t := by
  have hw := criticalWeight_pos (t := t) hσ
  have hr := (criticalAnchoredRoot_weight_bounds hσ hsector ht hq).1
  have hrp : 0 < ‖criticalAnchoredRoot σ t (g t + AE 1)‖ := by linarith
  change ‖criticalVelocity / criticalAnchoredRoot σ t (g t + AE 1)‖ ≤ _
  rw [norm_div, criticalVelocity_norm]
  calc
    _ ≤ criticalSpeed / (criticalWeight ‖σ‖ t / 4) :=
      div_le_div_of_nonneg_left criticalSpeed_pos.le (by positivity) hr
    _ = _ := by field_simp

lemma criticalPhysicalField_energy_bound {x σ : ℂ} (g : ℝ → ℂ) (AE : PrefixState)
    (hx : 0 < ‖x‖) (hσ : 0 < ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hA : ‖AE 0‖ ≤ ‖x‖ / 2)
    (hq : ‖prefixRootFactor ((g t + AE 1) / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖criticalPhysicalField x σ g t AE 1‖ ≤ criticalSpeed *
      (16 * ‖σ + (g t + AE 1)‖ / (‖x‖ * criticalWeight ‖σ‖ t) +
        16 * criticalWeight ‖σ‖ t * ‖AE 0‖ / ‖x‖ ^ 2 + 32 / ‖x‖ ^ 4) := by
  have hw := criticalWeight_pos (t := t) hσ
  have hX := critical_shift_inverse_bound hx hA
  have hR := criticalAnchoredRoot_zero_neighbour hσ hsector ht hq
  have hz := critical_zero_root_weight_upper hσ ht
  have hXdiff : ‖(x + AE 0)⁻¹ - x⁻¹‖ ≤ 4 * ‖AE 0‖ / ‖x‖ ^ 2 := by
    have hh := critical_shift_inverse_difference hx hA
      (show ‖(0 : ℂ)‖ ≤ ‖x‖ / 2 by simpa using (div_nonneg hx.le (by norm_num)))
    simpa only [add_zero, sub_zero] using hh
  have he : criticalAnchoredRoot σ t (g t + AE 1) / (x + AE 0) - criticalReferenceRoot 0 t / x =
      (criticalAnchoredRoot σ t (g t + AE 1) - criticalReferenceRoot 0 t) * (x + AE 0)⁻¹ +
        criticalReferenceRoot 0 t * ((x + AE 0)⁻¹ - x⁻¹) := by ring
  have hres : ‖criticalAnchoredRoot σ t (g t + AE 1) / (x + AE 0) - criticalReferenceRoot 0 t / x‖ ≤
      8 * ‖σ + (g t + AE 1)‖ / (‖x‖ * criticalWeight ‖σ‖ t) +
        8 * criticalWeight ‖σ‖ t * ‖AE 0‖ / ‖x‖ ^ 2 := by
    rw [he]
    calc
      _ ≤ ‖(criticalAnchoredRoot σ t (g t + AE 1) - criticalReferenceRoot 0 t) * (x + AE 0)⁻¹‖ +
          ‖criticalReferenceRoot 0 t * ((x + AE 0)⁻¹ - x⁻¹)‖ := norm_add_le _ _
      _ = ‖criticalAnchoredRoot σ t (g t + AE 1) - criticalReferenceRoot 0 t‖ * ‖(x + AE 0)⁻¹‖ +
          ‖criticalReferenceRoot 0 t‖ * ‖(x + AE 0)⁻¹ - x⁻¹‖ := by rw [norm_mul, norm_mul]
      _ ≤ (4 * ‖σ + (g t + AE 1)‖ / criticalWeight ‖σ‖ t) * (2 / ‖x‖) +
          (2 * criticalWeight ‖σ‖ t) * (4 * ‖AE 0‖ / ‖x‖ ^ 2) := by gcongr
      _ = _ := by ring
  change ‖criticalVelocity * (-2 * (criticalAnchoredRoot σ t (g t + AE 1) / (x + AE 0) -
    criticalReferenceRoot 0 t / x) + (784 / 625 : ℂ) / (x + AE 0) ^ 4)‖ ≤ _
  rw [norm_mul, criticalVelocity_norm]
  apply mul_le_mul_of_nonneg_left _ criticalSpeed_pos.le
  calc
    _ ≤ ‖-2 * (criticalAnchoredRoot σ t (g t + AE 1) / (x + AE 0) -
          criticalReferenceRoot 0 t / x)‖ + ‖(784 / 625 : ℂ) / (x + AE 0) ^ 4‖ := norm_add_le _ _
    _ = 2 * ‖criticalAnchoredRoot σ t (g t + AE 1) / (x + AE 0) -
          criticalReferenceRoot 0 t / x‖ + (784 / 625 : ℝ) * ‖(x + AE 0)⁻¹‖ ^ 4 := by
      simp only [norm_mul, div_eq_mul_inv]
      norm_num
    _ ≤ 2 * (8 * ‖σ + (g t + AE 1)‖ / (‖x‖ * criticalWeight ‖σ‖ t) +
          8 * criticalWeight ‖σ‖ t * ‖AE 0‖ / ‖x‖ ^ 2) + 2 * (2 / ‖x‖) ^ 4 := by
      have ha : (784 / 625 : ℝ) ≤ 2 := by norm_num
      gcongr
    _ = _ := by ring

lemma criticalPhysicalField_time_difference {x σ : ℂ} (g : ℝ → ℂ) (AE BE : PrefixState)
    (hσ : 0 < ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hqA : ‖prefixRootFactor ((g t + AE 1) / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4)
    (hqB : ‖prefixRootFactor ((g t + BE 1) / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖criticalPhysicalField x σ g t AE 0 - criticalPhysicalField x σ g t BE 0‖ ≤
      criticalSpeed * (32 * ‖AE 1 - BE 1‖ / criticalWeight ‖σ‖ t ^ 3) := by
  have hh := criticalAnchoredRoot_inverse_difference hσ hsector ht hqA hqB
  simp only [add_sub_add_left_eq_sub] at hh
  have he : criticalPhysicalField x σ g t AE 0 - criticalPhysicalField x σ g t BE 0 =
      criticalVelocity * ((criticalAnchoredRoot σ t (g t + AE 1))⁻¹ -
        (criticalAnchoredRoot σ t (g t + BE 1))⁻¹) := by
    change criticalVelocity / _ - criticalVelocity / _ = _
    ring
  rw [he, norm_mul, criticalVelocity_norm]
  exact mul_le_mul_of_nonneg_left hh criticalSpeed_pos.le

lemma criticalPhysicalField_energy_difference {x σ : ℂ} (g : ℝ → ℂ) (AE BE : PrefixState)
    (hx : 0 < ‖x‖) (hσ : 0 < ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hA : ‖AE 0‖ ≤ ‖x‖ / 2) (hB : ‖BE 0‖ ≤ ‖x‖ / 2)
    (hqA : ‖prefixRootFactor ((g t + AE 1) / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4)
    (hqB : ‖prefixRootFactor ((g t + BE 1) / criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖criticalPhysicalField x σ g t AE 1 - criticalPhysicalField x σ g t BE 1‖ ≤
      criticalSpeed * (8 * ‖AE 1 - BE 1‖ / (‖x‖ * criticalWeight ‖σ‖ t) +
        32 * criticalWeight ‖σ‖ t * ‖AE 0 - BE 0‖ / ‖x‖ ^ 2 +
          256 * ‖AE 0 - BE 0‖ / ‖x‖ ^ 5) := by
  have hw := criticalWeight_pos (t := t) hσ
  have hX := critical_shift_inverse_bound hx hA
  have hXi := critical_shift_inverse_difference hx hA hB
  have hX4 := critical_shift_four_inverse_difference hx hA hB
  have hR := criticalAnchoredRoot_difference hσ hsector ht hqA hqB
  simp only [add_sub_add_left_eq_sub] at hR
  have hRb := (criticalAnchoredRoot_weight_bounds hσ hsector ht hqB).2
  have he : criticalAnchoredRoot σ t (g t + AE 1) / (x + AE 0) -
      criticalAnchoredRoot σ t (g t + BE 1) / (x + BE 0) =
      (criticalAnchoredRoot σ t (g t + AE 1) - criticalAnchoredRoot σ t (g t + BE 1)) *
        (x + AE 0)⁻¹ + criticalAnchoredRoot σ t (g t + BE 1) *
          ((x + AE 0)⁻¹ - (x + BE 0)⁻¹) := by ring
  have hres : ‖criticalAnchoredRoot σ t (g t + AE 1) / (x + AE 0) -
      criticalAnchoredRoot σ t (g t + BE 1) / (x + BE 0)‖ ≤
      4 * ‖AE 1 - BE 1‖ / (‖x‖ * criticalWeight ‖σ‖ t) +
        16 * criticalWeight ‖σ‖ t * ‖AE 0 - BE 0‖ / ‖x‖ ^ 2 := by
    rw [he]
    calc
      _ ≤ ‖(criticalAnchoredRoot σ t (g t + AE 1) - criticalAnchoredRoot σ t (g t + BE 1)) *
          (x + AE 0)⁻¹‖ + ‖criticalAnchoredRoot σ t (g t + BE 1) *
            ((x + AE 0)⁻¹ - (x + BE 0)⁻¹)‖ := norm_add_le _ _
      _ = ‖criticalAnchoredRoot σ t (g t + AE 1) - criticalAnchoredRoot σ t (g t + BE 1)‖ *
          ‖(x + AE 0)⁻¹‖ + ‖criticalAnchoredRoot σ t (g t + BE 1)‖ *
            ‖(x + AE 0)⁻¹ - (x + BE 0)⁻¹‖ := by rw [norm_mul, norm_mul]
      _ ≤ (2 * ‖AE 1 - BE 1‖ / criticalWeight ‖σ‖ t) * (2 / ‖x‖) +
          (4 * criticalWeight ‖σ‖ t) * (4 * ‖AE 0 - BE 0‖ / ‖x‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hfield : criticalPhysicalField x σ g t AE 1 - criticalPhysicalField x σ g t BE 1 =
      criticalVelocity * (-2 * (criticalAnchoredRoot σ t (g t + AE 1) / (x + AE 0) -
        criticalAnchoredRoot σ t (g t + BE 1) / (x + BE 0)) + (784 / 625 : ℂ) *
          (((x + AE 0)⁻¹) ^ 4 - ((x + BE 0)⁻¹) ^ 4)) := by
    change criticalVelocity * _ - criticalVelocity * _ = _
    simp only [div_eq_mul_inv, inv_pow]
    ring
  rw [hfield, norm_mul, criticalVelocity_norm]
  apply mul_le_mul_of_nonneg_left _ criticalSpeed_pos.le
  calc
    _ ≤ ‖-2 * (criticalAnchoredRoot σ t (g t + AE 1) / (x + AE 0) -
          criticalAnchoredRoot σ t (g t + BE 1) / (x + BE 0))‖ + ‖(784 / 625 : ℂ) *
            (((x + AE 0)⁻¹) ^ 4 - ((x + BE 0)⁻¹) ^ 4)‖ := norm_add_le _ _
    _ = 2 * ‖criticalAnchoredRoot σ t (g t + AE 1) / (x + AE 0) -
          criticalAnchoredRoot σ t (g t + BE 1) / (x + BE 0)‖ + (784 / 625 : ℝ) *
            ‖((x + AE 0)⁻¹) ^ 4 - ((x + BE 0)⁻¹) ^ 4‖ := by
      simp only [norm_mul]
      norm_num
    _ ≤ 2 * (4 * ‖AE 1 - BE 1‖ / (‖x‖ * criticalWeight ‖σ‖ t) +
          16 * criticalWeight ‖σ‖ t * ‖AE 0 - BE 0‖ / ‖x‖ ^ 2) +
            2 * (128 * ‖AE 0 - BE 0‖ / ‖x‖ ^ 5) := by
      have ha : (784 / 625 : ℝ) ≤ 2 := by norm_num
      gcongr
    _ = _ := by ring

/-- A pointwise integrable majorant controls the genuine BCF Picard map.
The majorant is allowed to have an arbitrarily high narrow peak. -/
lemma weightedPicardImage_norm
    (F : PrefixTime × PrefixStateBall 1 → PrefixState) (hF : Continuous F)
    (k : ℝ → ℝ) (hk : Continuous k)
    (hbound : ∀ p, ‖F p‖ ≤ k p.1)
    (hmass : ∀ t : PrefixTime, ∫ u in (0 : ℝ)..(t : ℝ), k u ≤ 1 / 4)
    (b : PrefixState) (hb : ‖b‖ ≤ 1 / 4)
    (f : PrefixSpace) (hf : ‖f‖ ≤ 1) :
    ‖prefixPicardImage F hF b f hf‖ ≤ 1 / 2 := by
  apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
  intro t
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) t.property.1
    (f := prefixRestrictedField F f hf) (g := k) (Filter.Eventually.of_forall fun u hu => by
      have hup : prefixProjection u = ⟨u, ⟨hu.1.le, hu.2.trans t.property.2⟩⟩ :=
        projIcc_of_mem zero_le_one ⟨hu.1.le, hu.2.trans t.property.2⟩
      have hh := hbound (prefixProjection u, prefixStateLift f hf (prefixProjection u))
      simpa only [prefixRestrictedField, hup] using hh)
    (hk.intervalIntegrable 0 t)
  change ‖b + ∫ u in (0 : ℝ)..(t : ℝ), prefixRestrictedField F f hf u‖ ≤ _
  exact (norm_add_le _ _).trans (by linarith [hmass t])

lemma weightedPicardImage_sub_norm
    (F : PrefixTime × PrefixStateBall 1 → PrefixState) (hF : Continuous F)
    (k : ℝ → ℝ) (hk : Continuous k) (hk0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ k t)
    (hbound : ∀ t a b, ‖F (t, a) - F (t, b)‖ ≤
      k t * ‖(a : PrefixState) - (b : PrefixState)‖)
    (hmass : ∀ t : PrefixTime, ∫ u in (0 : ℝ)..(t : ℝ), k u ≤ 1 / 2)
    (b : PrefixState) (f g : PrefixSpace) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖prefixPicardImage F hF b f hf - prefixPicardImage F hF b g hg‖ ≤
      (1 / 2 : ℝ) * ‖f - g‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  have hcf := prefixRestrictedField_continuous F hF f hf
  have hcg := prefixRestrictedField_continuous F hF g hg
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) t.property.1
    (f := fun u => prefixRestrictedField F f hf u - prefixRestrictedField F g hg u)
    (g := fun u => k u * ‖f - g‖) (Filter.Eventually.of_forall fun u hu => by
      have hum : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans t.property.2⟩
      have hup : (prefixProjection u : ℝ) = u := by
        simp only [prefixProjection, projIcc_of_mem zero_le_one hum]
      have hh := hbound (prefixProjection u) (prefixStateLift f hf (prefixProjection u))
        (prefixStateLift g hg (prefixProjection u))
      apply hh.trans
      rw [hup]
      exact mul_le_mul_of_nonneg_left ((f - g).norm_coe_le_norm (prefixProjection u)) (hk0 u hum))
    ((hk.mul continuous_const).intervalIntegrable 0 t)
  change ‖(b + ∫ u in (0 : ℝ)..(t : ℝ), prefixRestrictedField F f hf u) -
    (b + ∫ u in (0 : ℝ)..(t : ℝ), prefixRestrictedField F g hg u)‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (hcf.intervalIntegrable 0 t) (hcg.intervalIntegrable 0 t)]
  apply hi.trans
  rw [intervalIntegral.integral_mul_const]
  calc
    _ ≤ (1 / 2 : ℝ) * ‖f - g‖ :=
      mul_le_mul_of_nonneg_right (hmass t) (norm_nonneg _)

/-- Complete closed-ball Banach with genuinely integrated bounds. Neither
self-mapping nor contraction of the Picard operator is a hypothesis. -/
theorem exists_weighted_prefix_flow
    (F : PrefixTime × PrefixStateBall 1 → PrefixState) (hF : Continuous F)
    (k0 k1 : ℝ → ℝ) (hc0 : Continuous k0) (hc1 : Continuous k1)
    (hk1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ k1 t)
    (hb0 : ∀ p, ‖F p‖ ≤ k0 p.1)
    (hb1 : ∀ t a b, ‖F (t, a) - F (t, b)‖ ≤
      k1 t * ‖(a : PrefixState) - (b : PrefixState)‖)
    (hi0 : ∀ t : PrefixTime, ∫ u in (0 : ℝ)..(t : ℝ), k0 u ≤ 1 / 4)
    (hi1 : ∀ t : PrefixTime, ∫ u in (0 : ℝ)..(t : ℝ), k1 u ≤ 1 / 2)
    (b : PrefixState) (hb : ‖b‖ ≤ 1 / 4) :
    ∃ (f : PrefixSpace) (hf : ‖f‖ ≤ 1), ‖f‖ ≤ 1 / 2 ∧ f ⟨0, by norm_num⟩ = b ∧
      (∀ t : PrefixTime, f t = b +
        ∫ u in (0 : ℝ)..(t : ℝ), prefixRestrictedField F f hf u) ∧
      ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
        (F (t, prefixStateLift f hf t)) (Icc (0 : ℝ) 1) t := by
  let S := closedBall (0 : PrefixSpace) 1
  have hnorm (f : S) : ‖(f : PrefixSpace)‖ ≤ 1 := by
    simpa only [S, mem_closedBall, dist_zero_right] using f.property
  let T : S → S := fun f => ⟨prefixPicardImage F hF b f (hnorm f), by
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact (weightedPicardImage_norm F hF k0 hc0 hb0 hi0 b hb f (hnorm f)).trans (by norm_num)⟩
  have hT : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    change dist (prefixPicardImage F hF b f (hnorm f))
      (prefixPicardImage F hF b g (hnorm g)) ≤ (1 / 2 : ℝ≥0) * dist (f : PrefixSpace) g
    simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact weightedPicardImage_sub_norm F hF k1 hc1 hk1 hb1 hi1 b f g (hnorm f) (hnorm g)
  let : Nonempty S := ⟨⟨0, mem_closedBall_self (by norm_num)⟩⟩
  let : CompleteSpace S := isClosed_closedBall.isComplete.completeSpace_coe
  let f : S := hT.fixedPoint T
  have heq : prefixPicardImage F hF b f (hnorm f) = (f : PrefixSpace) :=
    congrArg Subtype.val hT.fixedPoint_isFixedPt
  have hval (t : PrefixTime) : f.val t = b +
      ∫ u in (0 : ℝ)..(t : ℝ), prefixRestrictedField F f (hnorm f) u := by
    exact congrArg (fun g : PrefixSpace => g t) heq.symm
  refine ⟨f, hnorm f, ?_, ?_, hval, ?_⟩
  · rw [← heq]
    exact weightedPicardImage_norm F hF k0 hc0 hb0 hi0 b hb f (hnorm f)
  · simpa only [intervalIntegral.integral_same, add_zero] using hval ⟨0, by norm_num⟩
  · intro t
    have hc := prefixRestrictedField_continuous F hF f (hnorm f)
    have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add b
    have hw (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        (f : PrefixSpace) (prefixProjection u) = b +
          ∫ v in (0 : ℝ)..u, prefixRestrictedField F f (hnorm f) v := by
      simpa only [prefixProjection, projIcc_of_mem zero_le_one hu] using hval ⟨u, hu⟩
    have hh := hd.hasDerivWithinAt.congr_of_mem hw t.property
    simpa only [prefixRestrictedField, prefixProjection,
      projIcc_of_mem zero_le_one t.property] using hh

lemma criticalWeight_ne_zero {ε t : ℝ} (hε : 0 < ε) : criticalWeight ε t ≠ 0 :=
  (criticalWeight_pos hε).ne'

lemma critical_weighted_kernel_mass {ε ρ a b c d : ℝ}
    (hε : 0 < ε) (hρ : 1 ≤ ρ) (hε1 : ε ≤ 1) (hεlo : 4 / ρ ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ u in (0 : ℝ)..t, criticalSpeed *
      (a / criticalWeight ε u ^ 3 + b / criticalWeight ε u + c * criticalWeight ε u + d)) ≤
        a * ρ / 2 + 12 * b * (1 + Real.log ρ) + 8 * c + 2 * d := by
  have hρp : 0 < ρ := by linarith
  have hwc := criticalWeight_continuous ε
  have hw0 (u : ℝ) : criticalWeight ε u ≠ 0 := criticalWeight_ne_zero hε
  have hci : Continuous (fun u => criticalSpeed / criticalWeight ε u ^ 3) :=
    continuous_const.div (hwc.pow 3) (fun u => pow_ne_zero 3 (hw0 u))
  have hcj : Continuous (fun u => criticalSpeed / criticalWeight ε u) :=
    continuous_const.div hwc hw0
  have hck : Continuous (fun u => criticalSpeed * criticalWeight ε u) :=
    continuous_const.mul hwc
  have hi := critical_inverse_cube_integral (t := t) hε
  have hj := critical_inverse_weight_integral hε hε1 ht
  have hk := critical_weight_integral hε hε1 ht
  have he : 2 / ε ≤ ρ / 2 := by
    apply (div_le_iff₀ hε).mpr
    have hh := (div_le_iff₀ hρp).mp hεlo
    nlinarith
  have hh0 : ε⁻¹ ≤ ρ := by
    rw [← one_div]
    apply (div_le_iff₀ hε).mpr
    have hh := (div_le_iff₀ hρp).mp hεlo
    nlinarith
  have hlog : Real.log (1 / ε) ≤ Real.log ρ := by
    rw [one_div]
    exact Real.log_le_log (inv_pos.mpr hε) hh0
  have hlin :
      (∫ u in (0 : ℝ)..t, criticalSpeed *
        (a / criticalWeight ε u ^ 3 + b / criticalWeight ε u + c * criticalWeight ε u + d)) =
      a * (∫ u in (0 : ℝ)..t, criticalSpeed / criticalWeight ε u ^ 3) +
        b * (∫ u in (0 : ℝ)..t, criticalSpeed / criticalWeight ε u) +
        c * (∫ u in (0 : ℝ)..t, criticalSpeed * criticalWeight ε u) + d * criticalSpeed * t := by
    have heq (u : ℝ) : criticalSpeed *
        (a / criticalWeight ε u ^ 3 + b / criticalWeight ε u + c * criticalWeight ε u + d) =
        a * (criticalSpeed / criticalWeight ε u ^ 3) +
        b * (criticalSpeed / criticalWeight ε u) +
        c * (criticalSpeed * criticalWeight ε u) + d * criticalSpeed := by ring
    simp_rw [heq]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add]
    · simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
      ring
    all_goals (apply Continuous.intervalIntegrable; fun_prop)
  rw [hlin]
  have hia := (le_abs_self _).trans (hi.trans he)
  have hjb : (∫ u in (0 : ℝ)..t, criticalSpeed / criticalWeight ε u) ≤
      12 * (1 + Real.log ρ) := by linarith
  have hlast : d * criticalSpeed * t ≤ 2 * d := by
    nlinarith [criticalSpeed_le_two, criticalSpeed_pos, ht.1, ht.2,
      mul_nonneg hd (sub_nonneg.mpr ht.2)]
  nlinarith [mul_le_mul_of_nonneg_left hia ha, mul_le_mul_of_nonneg_left hjb hb,
    mul_le_mul_of_nonneg_left hk hc]

lemma critical_tube_ratio_bound {x σ E : ℂ} {Cg KE L : ℝ}
    (hx : 0 < ‖x‖) (hσ : 0 < ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im)
    (hCg : 0 ≤ Cg) (hKE : 0 ≤ KE) (hL : 0 ≤ L)
    (heps : 4 / ‖x‖ ≤ ‖σ‖) (g : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hg : ‖g t‖ ≤ Cg * ‖criticalCoordinate t‖ ^ 2 / ‖x‖)
    (hE : ‖E‖ ≤ KE * L / ‖x‖ ^ 2) :
    ‖(g t + E) / criticalReferenceRoot σ t ^ 2‖ ≤ (4 * Cg + KE * L) / ‖x‖ := by
  have hw := criticalWeight_pos (t := t) hσ
  have hr := (criticalReferenceRoot_weight_bounds hσ hsector ht).1
  have hrp : 0 < ‖criticalReferenceRoot σ t‖ := by linarith
  have hrs : criticalWeight ‖σ‖ t ^ 2 / 4 ≤ ‖criticalReferenceRoot σ t‖ ^ 2 := by
    nlinarith [sq_nonneg (‖criticalReferenceRoot σ t‖ - criticalWeight ‖σ‖ t / 2)]
  have hden : (‖criticalCoordinate t‖ ^ 2 + ‖σ‖) / 4 ≤
      ‖criticalReferenceRoot σ t‖ ^ 2 := by rwa [criticalWeight_sq hσ] at hrs
  have he : 4 ≤ ‖σ‖ * ‖x‖ := (div_le_iff₀ hx).mp heps
  have hmain : Cg * ‖criticalCoordinate t‖ ^ 2 / ‖x‖ + KE * L / ‖x‖ ^ 2 ≤
      ((4 * Cg + KE * L) / ‖x‖) * ((‖criticalCoordinate t‖ ^ 2 + ‖σ‖) / 4) := by
    apply (mul_le_mul_iff_left₀ (show 0 < 4 * ‖x‖ ^ 2 by positivity)).mp
    have hke : 4 * (KE * L) ≤ (KE * L) * (‖σ‖ * ‖x‖) :=
      by nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg hKE hL)]
    have hCgσ := mul_nonneg (mul_nonneg hCg hσ.le) hx.le
    have hKEγ := mul_nonneg (mul_nonneg (mul_nonneg hKE hL)
      (sq_nonneg ‖criticalCoordinate t‖)) hx.le
    field_simp
    nlinarith
  rw [norm_div, norm_pow]
  apply (div_le_iff₀ (pow_pos hrp 2)).mpr
  calc
    _ ≤ Cg * ‖criticalCoordinate t‖ ^ 2 / ‖x‖ + KE * L / ‖x‖ ^ 2 :=
      (norm_add_le _ _).trans (add_le_add hg hE)
    _ ≤ ((4 * Cg + KE * L) / ‖x‖) * ((‖criticalCoordinate t‖ ^ 2 + ‖σ‖) / 4) := hmain
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- The anisotropic coordinates are genuine linear rescalings of the two
original state coordinates, not two independently selected trajectories. -/
def criticalStateScale (KA KE ρ L : ℝ) (z : PrefixState) : PrefixState :=
  ![((KA * L : ℝ) : ℂ) * z 0, ((KE * L / ρ ^ 2 : ℝ) : ℂ) * z 1]

def criticalStateUnscale (KA KE ρ L : ℝ) (z : PrefixState) : PrefixState :=
  ![z 0 / ((KA * L : ℝ) : ℂ), z 1 / ((KE * L / ρ ^ 2 : ℝ) : ℂ)]

lemma criticalStateScale_bounds {KA KE ρ L : ℝ} {z : PrefixState}
    (hKA : 0 ≤ KA) (hKE : 0 ≤ KE) (hL : 0 ≤ L) (hz : ‖z‖ ≤ 1) :
    ‖criticalStateScale KA KE ρ L z 0‖ ≤ KA * L ∧
      ‖criticalStateScale KA KE ρ L z 1‖ ≤ KE * L / ρ ^ 2 := by
  have hn (j : Fin 2) : ‖z j‖ ≤ 1 := (norm_le_pi_norm z j).trans hz
  constructor
  · change ‖((KA * L : ℝ) : ℂ) * z 0‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hKA hL)]
    nlinarith [mul_nonneg (mul_nonneg hKA hL) (by linarith [hn 0] : 0 ≤ 1 - ‖z 0‖)]
  · change ‖((KE * L / ρ ^ 2 : ℝ) : ℂ) * z 1‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ KE * L / ρ ^ 2 by positivity)
      (by linarith [hn 1] : 0 ≤ 1 - ‖z 1‖)]

lemma criticalStateScale_sub_bounds {KA KE ρ L : ℝ} (z v : PrefixState)
    (hKA : 0 ≤ KA) (hKE : 0 ≤ KE) (hL : 0 ≤ L) :
    ‖criticalStateScale KA KE ρ L z 0 - criticalStateScale KA KE ρ L v 0‖ ≤
      KA * L * ‖z - v‖ ∧
    ‖criticalStateScale KA KE ρ L z 1 - criticalStateScale KA KE ρ L v 1‖ ≤
      KE * L / ρ ^ 2 * ‖z - v‖ := by
  have he (a u v : ℂ) : a * u - a * v = a * (u - v) := by ring
  constructor
  · change ‖((KA * L : ℝ) : ℂ) * z 0 - ((KA * L : ℝ) : ℂ) * v 0‖ ≤ _
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hKA hL)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (z - v) 0) (mul_nonneg hKA hL)
  · change ‖((KE * L / ρ ^ 2 : ℝ) : ℂ) * z 1 -
        ((KE * L / ρ ^ 2 : ℝ) : ℂ) * v 1‖ ≤ _
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (z - v) 1) (by positivity)

lemma criticalStateScale_inverse {KA KE ρ L : ℝ}
    (hKA : 0 < KA) (hKE : 0 < KE) (hρ : 0 < ρ) (hL : 0 < L) (z : PrefixState) :
    criticalStateScale KA KE ρ L (criticalStateUnscale KA KE ρ L z) = z ∧
      criticalStateUnscale KA KE ρ L (criticalStateScale KA KE ρ L z) = z := by
  have hA : ((KA * L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hE : ((KE * L / ρ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  constructor
  · ext j
    fin_cases j
    · change ((KA * L : ℝ) : ℂ) * (z 0 / ((KA * L : ℝ) : ℂ)) = z 0
      exact mul_div_cancel₀ _ hA
    · change ((KE * L / ρ ^ 2 : ℝ) : ℂ) *
        (z 1 / ((KE * L / ρ ^ 2 : ℝ) : ℂ)) = z 1
      exact mul_div_cancel₀ _ hE
  · ext j
    fin_cases j
    · change (((KA * L : ℝ) : ℂ) * z 0) / ((KA * L : ℝ) : ℂ) = z 0
      exact mul_div_cancel_left₀ _ hA
    · change (((KE * L / ρ ^ 2 : ℝ) : ℂ) * z 1) /
        ((KE * L / ρ ^ 2 : ℝ) : ℂ) = z 1
      exact mul_div_cancel_left₀ _ hE

lemma critical_zero_root_continuousAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (criticalReferenceRoot 0) t := by
  have hP : ContinuousAt (fun u => nativeCubic (criticalCoordinate u) 0) t := by
    have hc := (criticalCoordinate_hasDerivAt t).continuousAt
    unfold nativeCubic
    fun_prop
  have hs : 0 ≤ (nativeCubic (criticalCoordinate t) 0).re ∨
      (nativeCubic (criticalCoordinate t) 0).im ≠ 0 := by
    by_cases he : criticalCoordinate t = 0
    · left
      rw [he]
      norm_num [nativeCubic]
    · right
      have hn : 0 < ‖criticalCoordinate t‖ := norm_pos_iff.mpr he
      have hh := criticalRadicand_im_lower ht
      nlinarith
  exact (Complex.continuousAt_sqrt hs).comp
    (f := fun u => nativeCubic (criticalCoordinate u) 0) hP

def criticalScaledField (x σ : ℂ) (g : ℝ → ℂ) (KA KE L : ℝ) :
    PrefixTime × PrefixStateBall 1 → PrefixState := fun p =>
  criticalStateUnscale KA KE ‖x‖ L
    (criticalPhysicalField x σ g p.1 (criticalStateScale KA KE ‖x‖ L p.2))

lemma critical_state_norm_le_add (z : PrefixState) : ‖z‖ ≤ ‖z 0‖ + ‖z 1‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  fin_cases j
  · change ‖z 0‖ ≤ _
    linarith [norm_nonneg (z 1)]
  · change ‖z 1‖ ≤ _
    linarith [norm_nonneg (z 0)]

lemma criticalScaledField_continuous {x σ : ℂ} {g : ℝ → ℂ} {KA KE L : ℝ}
    (hx : 0 < ‖x‖) (hσ : 0 < ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im)
    (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hA : ∀ p : PrefixTime × PrefixStateBall 1,
      ‖criticalStateScale KA KE ‖x‖ L p.2 0‖ ≤ ‖x‖ / 2)
    (hq : ∀ p : PrefixTime × PrefixStateBall 1,
      ‖(g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1) /
        criticalReferenceRoot σ p.1 ^ 2‖ ≤ 1 / 4)
    (hf : ∀ p : PrefixTime × PrefixStateBall 1,
      ‖prefixRootFactor ((g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1) /
        criticalReferenceRoot σ p.1 ^ 2) - 1‖ ≤ 1 / 4) :
    Continuous (criticalScaledField x σ g KA KE L) := by
  let Z := PrefixTime × PrefixStateBall 1
  have htc : Continuous (fun p : Z => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hgc : Continuous (fun p : Z => g p.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hg).comp continuous_fst
  have hzc (j : Fin 2) : Continuous (fun p : Z => criticalStateScale KA KE ‖x‖ L p.2 j) := by
    dsimp only [Z]
    fin_cases j
    · change Continuous (fun p : PrefixTime × PrefixStateBall 1 =>
        ((KA * L : ℝ) : ℂ) * (p.2 : PrefixState) 0)
      exact continuous_const.mul ((continuous_apply 0).comp
        (continuous_subtype_val.comp continuous_snd))
    · change Continuous (fun p : PrefixTime × PrefixStateBall 1 =>
        ((KE * L / ‖x‖ ^ 2 : ℝ) : ℂ) * (p.2 : PrefixState) 1)
      exact continuous_const.mul ((continuous_apply 1).comp
        (continuous_subtype_val.comp continuous_snd))
  have hEc := hgc.add (hzc 1)
  have hRc : Continuous (fun p : Z =>
      criticalAnchoredRoot σ p.1 (g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (criticalAnchoredRoot_joint_continuousAt hσ hsector p.1.property (hq p)).comp
      (f := fun p : Z => ((p.1 : ℝ), g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1))
      (htc.prodMk hEc).continuousAt
  have hR0c : Continuous (fun p : Z => criticalReferenceRoot 0 p.1) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (critical_zero_root_continuousAt p.1.property).comp
      (f := fun p : Z => (p.1 : ℝ)) htc.continuousAt
  have hRn (p : Z) : criticalAnchoredRoot σ p.1
      (g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1) ≠ 0 := by
    have hrl := (criticalAnchoredRoot_weight_bounds hσ hsector p.1.property (hf p)).1
    have hw := criticalWeight_pos (t := (p.1 : ℝ)) hσ
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hrl)
  have hXc : Continuous (fun p : Z => x + criticalStateScale KA KE ‖x‖ L p.2 0) :=
    continuous_const.add (hzc 0)
  have hXn (p : Z) : x + criticalStateScale KA KE ‖x‖ L p.2 0 ≠ 0 := by
    have hh := critical_shift_lower (hA p)
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hh)
  apply continuous_pi
  intro j
  fin_cases j
  · change Continuous (fun p : Z => (criticalVelocity /
      criticalAnchoredRoot σ p.1 (g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1)) /
        ((KA * L : ℝ) : ℂ))
    exact ((continuous_const.div hRc hRn).div_const _)
  · change Continuous (fun p : Z => (criticalVelocity * (-2 *
      (criticalAnchoredRoot σ p.1 (g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1) /
        (x + criticalStateScale KA KE ‖x‖ L p.2 0) - criticalReferenceRoot 0 p.1 / x) +
        (784 / 625 : ℂ) / (x + criticalStateScale KA KE ‖x‖ L p.2 0) ^ 4)) /
          ((KE * L / ‖x‖ ^ 2 : ℝ) : ℂ))
    exact (continuous_const.mul ((continuous_const.mul
      ((hRc.div hXc hXn).sub (hR0c.div_const x))).add
        (continuous_const.div (hXc.pow 4) (fun p => pow_ne_zero 4 (hXn p))))).div_const _

lemma criticalStateUnscale_norm {KA KE ρ L : ℝ}
    (hKA : 0 < KA) (hKE : 0 < KE) (hρ : 0 < ρ) (hL : 0 < L) (z : PrefixState) :
    ‖criticalStateUnscale KA KE ρ L z‖ ≤
      ‖z 0‖ / (KA * L) + ‖z 1‖ / (KE * L / ρ ^ 2) := by
  have hh := critical_state_norm_le_add (criticalStateUnscale KA KE ρ L z)
  convert hh using 1
  change _ = ‖z 0 / ((KA * L : ℝ) : ℂ)‖ + ‖z 1 / ((KE * L / ρ ^ 2 : ℝ) : ℂ)‖
  rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (mul_pos hKA hL), abs_of_pos (by positivity)]

lemma criticalScaledField_value_bound {x σ : ℂ} (g : ℝ → ℂ) {KA KE L Cs : ℝ}
    (hx : 0 < ‖x‖) (hσ : 0 < ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im)
    (hKA : 0 < KA) (hKE : 0 < KE) (hL : 0 < L)
    (p : PrefixTime × PrefixStateBall 1)
    (hA : ‖criticalStateScale KA KE ‖x‖ L p.2 0‖ ≤ ‖x‖ / 2)
    (hq : ‖prefixRootFactor ((g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1) /
      criticalReferenceRoot σ p.1 ^ 2) - 1‖ ≤ 1 / 4)
    (hS : ‖σ + (g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1)‖ ≤ Cs / ‖x‖) :
    ‖criticalScaledField x σ g KA KE L p‖ ≤ criticalSpeed *
      ((4 / KA + 16 * Cs / KE) / (L * criticalWeight ‖σ‖ p.1) +
        (16 * KA / KE) * criticalWeight ‖σ‖ p.1 + 32 / (KE * L * ‖x‖ ^ 2)) := by
  have ht := p.1.property
  have hz : ‖(p.2 : PrefixState)‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using p.2.property
  have hB := criticalStateScale_bounds (ρ := ‖x‖) hKA.le hKE.le hL.le hz
  have hw := criticalWeight_pos (t := (p.1 : ℝ)) hσ
  have hspeed : 0 ≤ criticalSpeed := criticalSpeed_pos.le
  have h0 := criticalPhysicalField_time_bound (x := x) g _ hσ hsector ht hq
  have h1 := criticalPhysicalField_energy_bound g _ hx hσ hsector ht hA hq
  change ‖criticalStateUnscale KA KE ‖x‖ L
    (criticalPhysicalField x σ g p.1 (criticalStateScale KA KE ‖x‖ L p.2))‖ ≤ _
  apply (criticalStateUnscale_norm hKA hKE hx hL _).trans
  calc
    _ ≤ (4 * criticalSpeed / criticalWeight ‖σ‖ p.1) / (KA * L) +
        (criticalSpeed * (16 * (Cs / ‖x‖) / (‖x‖ * criticalWeight ‖σ‖ p.1) +
          16 * criticalWeight ‖σ‖ p.1 * (KA * L) / ‖x‖ ^ 2 + 32 / ‖x‖ ^ 4)) /
            (KE * L / ‖x‖ ^ 2) := by
      gcongr
      exact h1.trans (by gcongr; exact hB.1)
    _ = _ := by field_simp; ring

lemma criticalStateUnscale_sub (KA KE ρ L : ℝ) (z v : PrefixState) :
    criticalStateUnscale KA KE ρ L z - criticalStateUnscale KA KE ρ L v =
      criticalStateUnscale KA KE ρ L (z - v) := by
  ext j
  fin_cases j
  · change z 0 / ((KA * L : ℝ) : ℂ) - v 0 / ((KA * L : ℝ) : ℂ) =
      (z 0 - v 0) / ((KA * L : ℝ) : ℂ)
    ring
  · change z 1 / ((KE * L / ρ ^ 2 : ℝ) : ℂ) - v 1 / ((KE * L / ρ ^ 2 : ℝ) : ℂ) =
      (z 1 - v 1) / ((KE * L / ρ ^ 2 : ℝ) : ℂ)
    ring

lemma criticalScaledField_difference_bound {x σ : ℂ} (g : ℝ → ℂ) {KA KE L : ℝ}
    (hx : 0 < ‖x‖) (hσ : 0 < ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im)
    (hKA : 0 < KA) (hKE : 0 < KE) (hL : 0 < L)
    (t : PrefixTime) (z v : PrefixStateBall 1)
    (hzA : ‖criticalStateScale KA KE ‖x‖ L z 0‖ ≤ ‖x‖ / 2)
    (hvA : ‖criticalStateScale KA KE ‖x‖ L v 0‖ ≤ ‖x‖ / 2)
    (hzq : ‖prefixRootFactor ((g t + criticalStateScale KA KE ‖x‖ L z 1) /
      criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4)
    (hvq : ‖prefixRootFactor ((g t + criticalStateScale KA KE ‖x‖ L v 1) /
      criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖criticalScaledField x σ g KA KE L (t, z) - criticalScaledField x σ g KA KE L (t, v)‖ ≤
      criticalSpeed * (32 * KE / (KA * ‖x‖ ^ 2 * criticalWeight ‖σ‖ t ^ 3) +
        8 / (‖x‖ * criticalWeight ‖σ‖ t) +
        (32 * KA / KE) * criticalWeight ‖σ‖ t +
        256 * KA / (KE * ‖x‖ ^ 3)) * ‖(z : PrefixState) - (v : PrefixState)‖ := by
  have hd := criticalStateScale_sub_bounds (ρ := ‖x‖) z v hKA.le hKE.le hL.le
  have hw := criticalWeight_pos (t := (t : ℝ)) hσ
  have hs : 0 ≤ criticalSpeed := criticalSpeed_pos.le
  have h0 := criticalPhysicalField_time_difference (x := x) g _ _ hσ hsector t.property hzq hvq
  have h1 := criticalPhysicalField_energy_difference g _ _ hx hσ hsector t.property hzA hvA hzq hvq
  unfold criticalScaledField
  rw [criticalStateUnscale_sub]
  apply (criticalStateUnscale_norm hKA hKE hx hL _).trans
  calc
    _ ≤ (criticalSpeed * (32 * (KE * L / ‖x‖ ^ 2 * ‖(z : PrefixState) - (v : PrefixState)‖) /
          criticalWeight ‖σ‖ t ^ 3)) / (KA * L) +
      (criticalSpeed * (8 * (KE * L / ‖x‖ ^ 2 * ‖(z : PrefixState) - (v : PrefixState)‖) /
          (‖x‖ * criticalWeight ‖σ‖ t) +
        32 * criticalWeight ‖σ‖ t * (KA * L * ‖(z : PrefixState) - (v : PrefixState)‖) / ‖x‖ ^ 2 +
        256 * (KA * L * ‖(z : PrefixState) - (v : PrefixState)‖) / ‖x‖ ^ 5)) /
        (KE * L / ‖x‖ ^ 2) := by
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ (by positivity)
        exact h0.trans (by gcongr; exact hd.2)
      · apply div_le_div_of_nonneg_right _ (by positivity)
        exact h1.trans (by gcongr <;> first | exact hd.1 | exact hd.2)
    _ = _ := by field_simp; ring

/-- The true scaled critical field has a genuine whole-interval fixed point.
Only explicit scalar tube and kernel-mass inequalities occur as premises;
self-mapping and contraction of its integral operator are proved internally. -/
theorem exists_centered_critical_flow {x σ : ℂ} (g : ℝ → ℂ) {KA KE L Cs : ℝ}
    (hx : 1 ≤ ‖x‖) (hσ : 0 < ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im)
    (hσ1 : ‖σ‖ ≤ 1) (hσlo : 4 / ‖x‖ ≤ ‖σ‖)
    (hKA : 0 < KA) (hKE : 0 < KE) (hL : 0 < L) (hCs : 0 ≤ Cs)
    (hLdef : L = 1 + Real.log ‖x‖) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hA : ∀ p : PrefixTime × PrefixStateBall 1,
      ‖criticalStateScale KA KE ‖x‖ L p.2 0‖ ≤ ‖x‖ / 2)
    (hq : ∀ p : PrefixTime × PrefixStateBall 1,
      ‖(g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1) /
        criticalReferenceRoot σ p.1 ^ 2‖ ≤ 1 / 4)
    (hf : ∀ p : PrefixTime × PrefixStateBall 1,
      ‖prefixRootFactor ((g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1) /
        criticalReferenceRoot σ p.1 ^ 2) - 1‖ ≤ 1 / 4)
    (hS : ∀ p : PrefixTime × PrefixStateBall 1,
      ‖σ + (g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1)‖ ≤ Cs / ‖x‖)
    (hm0 : 48 / KA + 192 * Cs / KE + 128 * KA / KE +
      64 / (KE * L * ‖x‖ ^ 2) ≤ 1 / 4)
    (hm1 : 16 * KE / (KA * ‖x‖) + 96 * L / ‖x‖ +
      256 * KA / KE + 512 * KA / (KE * ‖x‖ ^ 3) ≤ 1 / 2)
    (b : PrefixState) (hb : ‖b‖ ≤ 1 / 4) :
    ∃ (f : PrefixSpace) (hfn : ‖f‖ ≤ 1), ‖f‖ ≤ 1 / 2 ∧ f ⟨0, by norm_num⟩ = b ∧
      (∀ t : PrefixTime, f t = b + ∫ u in (0 : ℝ)..(t : ℝ),
        prefixRestrictedField (criticalScaledField x σ g KA KE L) f hfn u) ∧
      ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
        (criticalScaledField x σ g KA KE L (t, prefixStateLift f hfn t))
        (Icc (0 : ℝ) 1) t := by
  have hxp : 0 < ‖x‖ := by linarith
  let k0 := fun t => criticalSpeed *
    ((4 / KA + 16 * Cs / KE) / (L * criticalWeight ‖σ‖ t) +
      (16 * KA / KE) * criticalWeight ‖σ‖ t + 32 / (KE * L * ‖x‖ ^ 2))
  let k1 := fun t => criticalSpeed *
    (32 * KE / (KA * ‖x‖ ^ 2 * criticalWeight ‖σ‖ t ^ 3) +
      8 / (‖x‖ * criticalWeight ‖σ‖ t) +
      (32 * KA / KE) * criticalWeight ‖σ‖ t + 256 * KA / (KE * ‖x‖ ^ 3))
  have hwc := criticalWeight_continuous ‖σ‖
  have hwn (t : ℝ) : criticalWeight ‖σ‖ t ≠ 0 := criticalWeight_ne_zero hσ
  have hden0 (t : ℝ) : L * criticalWeight ‖σ‖ t ≠ 0 := mul_ne_zero hL.ne' (hwn t)
  have hden1 (t : ℝ) : KA * ‖x‖ ^ 2 * criticalWeight ‖σ‖ t ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hKA.ne' (pow_ne_zero 2 hxp.ne')) (pow_ne_zero 3 (hwn t))
  have hden2 (t : ℝ) : ‖x‖ * criticalWeight ‖σ‖ t ≠ 0 := mul_ne_zero hxp.ne' (hwn t)
  have hc0 : Continuous k0 := by unfold k0; fun_prop
  have hc1 : Continuous k1 := by unfold k1; fun_prop
  have hmass0 (t : PrefixTime) : ∫ u in (0 : ℝ)..(t : ℝ), k0 u ≤ 1 / 4 := by
    have hi := critical_weighted_kernel_mass hσ hx hσ1 hσlo
      (a := 0) (b := (4 / KA + 16 * Cs / KE) / L)
      (c := 16 * KA / KE) (d := 32 / (KE * L * ‖x‖ ^ 2))
      (by norm_num) (by positivity) (by positivity) (by positivity) t.property
    have hi' : (∫ u in (0 : ℝ)..(t : ℝ), k0 u) ≤
        48 / KA + 192 * Cs / KE + 128 * KA / KE + 64 / (KE * L * ‖x‖ ^ 2) := by
      convert hi using 1
      · congr 1
        funext u
        dsimp only [k0]
        ring
      · rw [← hLdef]
        field_simp
        ring
    exact hi'.trans hm0
  have hmass1 (t : PrefixTime) : ∫ u in (0 : ℝ)..(t : ℝ), k1 u ≤ 1 / 2 := by
    have hi := critical_weighted_kernel_mass hσ hx hσ1 hσlo
      (a := 32 * KE / (KA * ‖x‖ ^ 2)) (b := 8 / ‖x‖)
      (c := 32 * KA / KE) (d := 256 * KA / (KE * ‖x‖ ^ 3))
      (by positivity) (by positivity) (by positivity) (by positivity) t.property
    have hi' : (∫ u in (0 : ℝ)..(t : ℝ), k1 u) ≤
        16 * KE / (KA * ‖x‖) + 96 * L / ‖x‖ +
          256 * KA / KE + 512 * KA / (KE * ‖x‖ ^ 3) := by
      convert hi using 1
      · congr 1
        funext u
        dsimp only [k1]
        ring
      · rw [← hLdef]
        field_simp
        ring
    exact hi'.trans hm1
  have hF := criticalScaledField_continuous hxp hσ hsector hg hA hq hf
  apply exists_weighted_prefix_flow (criticalScaledField x σ g KA KE L) hF k0 k1 hc0 hc1
    (fun t _ => by
      dsimp [k1]
      have hw := criticalWeight_pos (t := t) hσ
      have hs := criticalSpeed_pos
      positivity)
    (fun p => criticalScaledField_value_bound g hxp hσ hsector hKA hKE hL p
      (hA p) (hf p) (hS p))
    (fun t z v => criticalScaledField_difference_bound g hxp hσ hsector hKA hKE hL t z v
      (hA (t, z)) (hA (t, v)) (hf (t, z)) (hf (t, v))) hmass0 hmass1 b hb

def criticalTimeConstant : ℝ := 100000000000000
def criticalEnergyConstant : ℝ := 10000000000000000000000
def criticalLogRadius (ρ : ℝ) : ℝ := 1 + Real.log ρ

/-- Every numerical tube and kernel-mass gate used below is eventually true.
The large fixed constants are verified here, rather than chosen by assertion. -/
theorem exists_critical_numeric_threshold {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) :
    ∃ T : ℝ, 0 < T ∧ ∀ ρ : ℝ, T ≤ ρ →
      1000000000000 ≤ ρ ∧ 1 ≤ criticalLogRadius ρ ∧
      (24 + criticalEnergyConstant * criticalLogRadius ρ) / ρ ≤ η ∧
      criticalTimeConstant * criticalLogRadius ρ ≤ ρ / 2 ∧
      criticalEnergyConstant * criticalLogRadius ρ / ρ ≤ 1 ∧
      48 / criticalTimeConstant + 192 * 57 / criticalEnergyConstant +
        128 * criticalTimeConstant / criticalEnergyConstant +
        64 / (criticalEnergyConstant * criticalLogRadius ρ * ρ ^ 2) ≤ 1 / 4 ∧
      16 * criticalEnergyConstant / (criticalTimeConstant * ρ) +
        96 * criticalLogRadius ρ / ρ + 256 * criticalTimeConstant / criticalEnergyConstant +
        512 * criticalTimeConstant / (criticalEnergyConstant * ρ ^ 3) ≤ 1 / 2 := by
  have hi : Tendsto (fun ρ : ℝ => ρ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl : Tendsto (fun ρ : ℝ => Real.log ρ / ρ) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hld : Tendsto (fun ρ => criticalLogRadius ρ / ρ) atTop (𝓝 0) := by
    convert hi.add hl using 1
    · funext ρ
      simp only [criticalLogRadius, add_div, one_div]
    · norm_num
  have htube : Tendsto (fun ρ => (24 + criticalEnergyConstant * criticalLogRadius ρ) / ρ)
      atTop (𝓝 0) := by
    convert (hi.const_mul 24).add (hld.const_mul criticalEnergyConstant) using 1
    · funext ρ
      simp only [div_eq_mul_inv]
      ring
    · norm_num
  have hrate : Tendsto (fun ρ => 16 * criticalEnergyConstant / (criticalTimeConstant * ρ) +
      96 * criticalLogRadius ρ / ρ) atTop (𝓝 0) := by
    convert (hi.const_mul (16 * criticalEnergyConstant / criticalTimeConstant)).add
      (hld.const_mul 96) using 1
    · funext ρ
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · norm_num
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((htube.eventually_lt_const hη).and
      (hrate.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨max T₀ 1000000000000, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1000000000000)
    (le_max_right _ _), ?_⟩
  intro ρ hρ
  have hρbig : 1000000000000 ≤ ρ := (le_max_right _ _).trans hρ
  have hρ1 : 1 ≤ ρ := by linarith
  have hρp : 0 < ρ := by linarith
  have hp := hT₀ ρ ((le_max_left _ _).trans hρ)
  have hL : 1 ≤ criticalLogRadius ρ := by
    unfold criticalLogRadius
    linarith [Real.log_nonneg hρ1]
  have hEtube : criticalEnergyConstant * criticalLogRadius ρ / ρ ≤ 1 := by
    have hh := (div_lt_iff₀ hρp).mp hp.1
    have hηρ := mul_le_mul_of_nonneg_right hη1 hρp.le
    norm_num only [criticalEnergyConstant] at hh ⊢
    apply (div_le_iff₀ hρp).mpr
    nlinarith
  have hAtube : criticalTimeConstant * criticalLogRadius ρ ≤ ρ / 2 := by
    have hh := (div_le_iff₀ hρp).mp hEtube
    norm_num only [criticalTimeConstant, criticalEnergyConstant] at *
    nlinarith
  have hsq : 1 ≤ ρ ^ 2 := by nlinarith
  have hcu : 1 ≤ ρ ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hsq hρp.le]
  have hden : criticalEnergyConstant ≤ criticalEnergyConstant * criticalLogRadius ρ * ρ ^ 2 := by
    have hc : 0 < criticalEnergyConstant := by norm_num [criticalEnergyConstant]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hL hsq (by norm_num) (by linarith)) hc.le]
  have hm0 : 64 / (criticalEnergyConstant * criticalLogRadius ρ * ρ ^ 2) ≤
      64 / criticalEnergyConstant := div_le_div_of_nonneg_left (by norm_num)
        (by norm_num [criticalEnergyConstant]) hden
  have hm1 : 512 * criticalTimeConstant / (criticalEnergyConstant * ρ ^ 3) ≤
      512 * criticalTimeConstant / criticalEnergyConstant :=
    div_le_div_of_nonneg_left (by norm_num [criticalTimeConstant])
      (by norm_num [criticalEnergyConstant])
      (by norm_num [criticalEnergyConstant] at *; nlinarith)
  refine ⟨hρbig, hL, hp.1.le, hAtube, hEtube, ?_, ?_⟩
  · norm_num [criticalTimeConstant, criticalEnergyConstant] at hm0 ⊢
    linarith
  · have hr := hp.2
    norm_num only [criticalTimeConstant, criticalEnergyConstant] at hm1 hr ⊢
    linarith

lemma critical_initial_unscale_bound {ρ L : ℝ} (hρ : 0 < ρ) (hL : 1 ≤ L)
    {A E : ℂ} (hA : ‖A‖ ≤ 30000) (hE : ‖E‖ ≤ 3000000000 / ρ ^ 2) :
    ‖criticalStateUnscale criticalTimeConstant criticalEnergyConstant ρ L ![A, E]‖ ≤ 1 / 4 := by
  have hLp : 0 < L := by linarith
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro j
  fin_cases j
  · change ‖A / ((criticalTimeConstant * L : ℝ) : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
      norm_num [criticalTimeConstant]; positivity)]
    apply (div_le_iff₀ (by norm_num [criticalTimeConstant]; positivity)).mpr
    norm_num only [criticalTimeConstant] at *
    linarith
  · change ‖E / ((criticalEnergyConstant * L / ρ ^ 2 : ℝ) : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
      norm_num [criticalEnergyConstant]; positivity)]
    apply (div_le_iff₀ (by norm_num [criticalEnergyConstant]; positivity)).mpr
    apply hE.trans
    have hh : (3000000000 : ℝ) ≤ (1 / 4) * criticalEnergyConstant * L := by
      norm_num only [criticalEnergyConstant]
      linarith
    convert div_le_div_of_nonneg_right hh (sq_nonneg ρ) using 1
    ring

/-- A genuine critical Picard curve with the required anisotropic scales.
Every tube, mass and initial-ball premise is supplied from its explicit normal
parameter bounds; no field self-map or contraction premise is exported. -/
theorem exists_uniform_centered_critical_flow : ∃ T : ℝ, 0 < T ∧
    ∀ (x σ : ℂ) (g : ℝ → ℂ) (A E : ℂ), T ≤ ‖x‖ →
      4 / ‖x‖ ≤ ‖σ‖ → ‖σ‖ ≤ 32 / ‖x‖ → ‖σ‖ ≤ 2 * σ.im →
      ContinuousOn g (Icc (0 : ℝ) 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ 6 * ‖criticalCoordinate t‖ ^ 2 / ‖x‖) →
      ‖A‖ ≤ 30000 → ‖E‖ ≤ 3000000000 / ‖x‖ ^ 2 →
      ∃ (f : PrefixSpace) (hfn : ‖f‖ ≤ 1), ‖f‖ ≤ 1 / 2 ∧
        f ⟨0, by norm_num⟩ = criticalStateUnscale criticalTimeConstant criticalEnergyConstant
          ‖x‖ (criticalLogRadius ‖x‖) ![A, E] ∧
        (∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
          (criticalScaledField x σ g criticalTimeConstant criticalEnergyConstant
            (criticalLogRadius ‖x‖) (t, prefixStateLift f hfn t)) (Icc (0 : ℝ) 1) t) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          ‖(g t + criticalStateScale criticalTimeConstant criticalEnergyConstant ‖x‖
            (criticalLogRadius ‖x‖) (f (prefixProjection t)) 1) /
              criticalReferenceRoot σ t ^ 2‖ ≤ 1 / 4 ∧
          ‖prefixRootFactor ((g t + criticalStateScale
            criticalTimeConstant criticalEnergyConstant ‖x‖
            (criticalLogRadius ‖x‖) (f (prefixProjection t)) 1) /
              criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4 := by
  obtain ⟨η, hη, hη1, hfac⟩ := exists_critical_factor_disk
  obtain ⟨T, hT, hgate⟩ := exists_critical_numeric_threshold hη hη1
  refine ⟨T, hT, ?_⟩
  intro x σ g A E hx hσlo hσhi hsector hgc hgb hA hE
  obtain ⟨hρbig, hL, htube, hAtube, hEtube, hm0, hm1⟩ := hgate ‖x‖ hx
  have hρ1 : 1 ≤ ‖x‖ := by linarith
  have hxp : 0 < ‖x‖ := by linarith
  have hσ : 0 < ‖σ‖ := lt_of_lt_of_le (by positivity) hσlo
  have hσ1 : ‖σ‖ ≤ 1 := hσhi.trans ((div_le_one hxp).mpr (by linarith))
  have hLp : 0 < criticalLogRadius ‖x‖ := by linarith
  have hKA : 0 < criticalTimeConstant := by norm_num [criticalTimeConstant]
  have hKE : 0 < criticalEnergyConstant := by norm_num [criticalEnergyConstant]
  let KA := criticalTimeConstant
  let KE := criticalEnergyConstant
  let L := criticalLogRadius ‖x‖
  have hscale (p : PrefixTime × PrefixStateBall 1) :
      ‖criticalStateScale KA KE ‖x‖ L p.2 0‖ ≤ KA * L ∧
      ‖criticalStateScale KA KE ‖x‖ L p.2 1‖ ≤ KE * L / ‖x‖ ^ 2 := by
    apply criticalStateScale_bounds hKA.le hKE.le hLp.le
    simpa only [mem_closedBall, dist_zero_right] using p.2.property
  have hAst (p : PrefixTime × PrefixStateBall 1) :
      ‖criticalStateScale KA KE ‖x‖ L p.2 0‖ ≤ ‖x‖ / 2 := (hscale p).1.trans hAtube
  have hqt (p : PrefixTime × PrefixStateBall 1) :
      ‖(g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1) / criticalReferenceRoot σ p.1 ^ 2‖ ≤ η := by
    have hh := critical_tube_ratio_bound hxp hσ hsector (by norm_num : (0 : ℝ) ≤ 6)
      hKE.le hLp.le hσlo g p.1.property (hgb p.1 p.1.property) (hscale p).2
    exact hh.trans (by norm_num only [show (4 : ℝ) * 6 = 24 by norm_num]; exact htube)
  have hqraw (p : PrefixTime × PrefixStateBall 1) :
      ‖(g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1) / criticalReferenceRoot σ p.1 ^ 2‖ ≤ 1 / 4 :=
    (hqt p).trans hη1
  have hqfac (p : PrefixTime × PrefixStateBall 1) :
      ‖prefixRootFactor ((g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1) /
        criticalReferenceRoot σ p.1 ^ 2) - 1‖ ≤ 1 / 4 := hfac _ (hqt p)
  have hSt (p : PrefixTime × PrefixStateBall 1) :
      ‖σ + (g p.1 + criticalStateScale KA KE ‖x‖ L p.2 1)‖ ≤ 57 / ‖x‖ := by
    have hγ := criticalCoordinate_norm_le p.1.property
    have hgsmall : ‖g p.1‖ ≤ 24 / ‖x‖ := (hgb p.1 p.1.property).trans
      (div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (criticalCoordinate p.1)]) hxp.le)
    have hEsmall : ‖criticalStateScale KA KE ‖x‖ L p.2 1‖ ≤ 1 / ‖x‖ := by
      apply (hscale p).2.trans
      have he := (div_le_iff₀ hxp).mp hEtube
      apply (div_le_iff₀ (pow_pos hxp 2)).mpr
      have heq : 1 / ‖x‖ * ‖x‖ ^ 2 = ‖x‖ := by field_simp
      rw [heq]
      simpa only [one_mul, KE, L] using he
    calc
      _ ≤ ‖σ‖ + (‖g p.1‖ + ‖criticalStateScale KA KE ‖x‖ L p.2 1‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ 32 / ‖x‖ + (24 / ‖x‖ + 1 / ‖x‖) :=
        add_le_add hσhi (add_le_add hgsmall hEsmall)
      _ = _ := by ring
  obtain ⟨f, hfn, hhalf, hinit, _, hdf⟩ := exists_centered_critical_flow g hρ1 hσ hsector
    hσ1 hσlo hKA hKE hLp (by norm_num : (0 : ℝ) ≤ 57) rfl hgc hAst hqraw hqfac hSt hm0 hm1
    (criticalStateUnscale KA KE ‖x‖ L ![A, E]) (critical_initial_unscale_bound hxp hL hA hE)
  refine ⟨f, hfn, hhalf, hinit, hdf, ?_⟩
  intro t ht
  have hp : prefixProjection t = ⟨t, ht⟩ := projIcc_of_mem zero_le_one ht
  let hu := prefixStateLift f hfn ⟨t, ht⟩
  refine ⟨?_, ?_⟩
  · simpa only [hu, prefixStateLift, KA, KE, L, hp] using hqraw (⟨t, ht⟩, hu)
  · simpa only [hu, prefixStateLift, KA, KE, L, hp] using hqfac (⟨t, ht⟩, hu)

end WP.Analysis.PainleveCriticalSegment
