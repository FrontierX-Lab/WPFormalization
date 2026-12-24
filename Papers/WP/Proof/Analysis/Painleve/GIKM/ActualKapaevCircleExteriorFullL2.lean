import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevCircleExteriorCrossL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The complete matching-circle and exterior-ray Cauchy integrations. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter MeasureTheory Set PainleveCauchyActual
open scoped ENNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private abbrev positiveHalf : Set ℝ := Ioc 0 (1 / 2)
private abbrev negativeHalf : Set ℝ := Ioc (-(1 / 2)) 0
private abbrev centeredPeriod : Set ℝ := Ioc (-(1 / 2)) (1 / 2)

private lemma centeredPeriod_map (θ₀ : AddCircle (1 : ℝ)) :
    MeasurePreserving (fun x : ℝ => θ₀ + (x : AddCircle (1 : ℝ)))
      (volume.restrict centeredPeriod) angularMeasure := by
  have hv : (volume : Measure (AddCircle (1 : ℝ))) = angularMeasure := by
    rw [volume_eq_smul_haarAddCircle]
    simp
  have h := AddCircle.measurePreserving_mk (1 : ℝ) (-(1 / 2))
  rw [hv, show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num] at h
  exact (measurePreserving_add_left angularMeasure θ₀).comp h

/-- A single physical angle has zero normalized angular measure. -/
theorem kapaev_matching_circle_angular_singleton_null (θ₀ : AddCircle (1 : ℝ)) :
    angularMeasure {θ₀} = 0 := by
  let g := fun t : ℝ => θ₀ + (t : AddCircle (1 : ℝ))
  have hp : MeasurePreserving g (volume.restrict centeredPeriod) angularMeasure :=
    centeredPeriod_map θ₀
  rw [← hp.measure_preimage (measurableSet_singleton θ₀).nullMeasurableSet,
    Measure.restrict_apply (hp.measurable (measurableSet_singleton θ₀))]
  apply measure_mono_null (t := {0}) _ (measure_singleton (0 : ℝ))
  intro t ht
  have hg : θ₀ + (t : AddCircle (1 : ℝ)) = θ₀ + ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simpa only [g, mem_preimage, mem_singleton_iff, AddCircle.coe_zero, add_zero] using ht.1
  have htI : t ∈ Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
    simpa only [show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num] using ht.2
  have h0I : (0 : ℝ) ∈ Ioc (-(1 / 2)) (-(1 / 2) + 1) := by norm_num
  have ht₀ := congrArg (AddCircle.equivIoc (1 : ℝ) (-(1 / 2))) (add_left_cancel hg)
  rw [AddCircle.equivIoc_coe_eq htI, AddCircle.equivIoc_coe_eq h0I] at ht₀
  exact congrArg Subtype.val ht₀

private lemma centeredPeriod_split : negativeHalf ∪ positiveHalf = centeredPeriod :=
  Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)

private lemma centeredHalves_disjoint : Disjoint negativeHalf positiveHalf := by
  exact Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2

private lemma reflectHalf_map :
    MeasurePreserving (fun t : ℝ => -t) (volume.restrict positiveHalf)
      (volume.restrict negativeHalf) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
    (s := negativeHalf) measurableSet_Ioc
  have hs : (fun t : ℝ => -t) ⁻¹' negativeHalf = Ico (0 : ℝ) (1 / 2) := by
    ext t
    constructor
    · intro ht
      exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
    · intro ht
      exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  rw [hs, restrict_Ico_eq_restrict_Ioc] at h
  exact h

private lemma angular_lintegral_split {F : AddCircle (1 : ℝ) → ℝ≥0∞} (hF : Measurable F)
    (θ₀ : AddCircle (1 : ℝ)) :
    (∫⁻ θ, F θ ∂angularMeasure) =
      (∫⁻ t : ℝ in positiveHalf, F (θ₀ + ((-t : ℝ) : AddCircle (1 : ℝ)))) +
      (∫⁻ t : ℝ in positiveHalf, F (θ₀ + (t : AddCircle (1 : ℝ)))) := by
  let g := fun x : ℝ => θ₀ + (x : AddCircle (1 : ℝ))
  have hp := centeredPeriod_map θ₀
  have hg : Measurable g := hp.measurable
  have hn := reflectHalf_map.lintegral_comp (hF.comp hg)
  simp only [Function.comp_apply, g] at hn
  rw [← hp.lintegral_comp hF, ← centeredPeriod_split,
    lintegral_union measurableSet_Ioc centeredHalves_disjoint, ← hn]

private lemma angular_integral_split {F : AddCircle (1 : ℝ) → ℂ}
    (hF : Measurable F) (hInt : Integrable F angularMeasure) (θ₀ : AddCircle (1 : ℝ)) :
    (∫ θ, F θ ∂angularMeasure) =
      (∫ t : ℝ in positiveHalf, F (θ₀ + ((-t : ℝ) : AddCircle (1 : ℝ)))) +
      (∫ t : ℝ in positiveHalf, F (θ₀ + (t : AddCircle (1 : ℝ)))) := by
  let g := fun x : ℝ => θ₀ + (x : AddCircle (1 : ℝ))
  have hp := centeredPeriod_map θ₀
  have hg : Measurable g := hp.measurable
  have h : IntegrableOn (F ∘ g) centeredPeriod := hp.integrable_comp_of_integrable hInt
  have hN : IntegrableOn (F ∘ g) negativeHalf :=
    h.mono_set (fun _ ht => ⟨ht.1, by linarith only [ht.2]⟩)
  have hP : IntegrableOn (F ∘ g) positiveHalf :=
    h.mono_set (fun _ ht => ⟨by linarith only [ht.1], ht.2⟩)
  have hpInt := integral_map_of_stronglyMeasurable (μ := volume.restrict centeredPeriod)
    hp.measurable hF.stronglyMeasurable
  rw [hp.map_eq] at hpInt
  have hnInt := reflectHalf_map.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (F ∘ g)
  simp only [Function.comp_apply, g] at hnInt
  rw [hpInt, ← centeredPeriod_split]
  change (∫ x in negativeHalf ∪ positiveHalf, (F ∘ g) x) = _
  rw [setIntegral_union centeredHalves_disjoint measurableSet_Ioc hN hP]
  simp only [Function.comp_apply, g, hnInt]

/-- The literal outgoing circle Cauchy factor in normalized angle. -/
def kapaevCircleExteriorKernel (a ε ρ s : ℝ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  (((a * ρ : ℝ) : ℂ) * fourier 1 θ) /
    (kapaevMatchingCircle a (a * ρ) θ - kapaevAiryScaledLeftRay a ε (ρ + s))

/-- The reverse Cauchy factor with the actual exterior-ray tangent. -/
def kapaevExteriorCircleKernel (a ε ρ : ℝ) (θ : AddCircle (1 : ℝ)) (s : ℝ) : ℂ :=
  ((a : ℂ) * kapaevAiryLeftHalfDirection ε ^ 2) /
    (kapaevAiryScaledLeftRay a ε (ρ + s) - kapaevMatchingCircle a (a * ρ) θ)

lemma measurable_kapaevCircleExteriorKernel (a ε ρ : ℝ) :
    Measurable (fun p : ℝ × AddCircle (1 : ℝ) => kapaevCircleExteriorKernel a ε ρ p.1 p.2) := by
  have hf := (map_continuous (fourier (T := (1 : ℝ)) 1)).measurable
  unfold kapaevCircleExteriorKernel kapaevMatchingCircle circleCauchyPoint kapaevAiryScaledLeftRay
  fun_prop

lemma measurable_kapaevExteriorCircleKernel (a ε ρ : ℝ) :
    Measurable (fun p : AddCircle (1 : ℝ) × ℝ => kapaevExteriorCircleKernel a ε ρ p.1 p.2) := by
  have hf := (map_continuous (fourier (T := (1 : ℝ)) 1)).measurable
  unfold kapaevExteriorCircleKernel kapaevMatchingCircle circleCauchyPoint kapaevAiryScaledLeftRay
  fun_prop

set_option maxHeartbeats 650000 in
-- The two angular changes of variables use the original restricted and Haar measures.
/-- The literal Cauchy integral from an entire original exterior ray into the whole
matching circle satisfies an L² bound in the original angular measure. -/
theorem kapaev_exterior_to_full_circle_lintegral_square {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) {f : ℝ → ℂ} (hf : Measurable f) :
    (∫⁻ θ, ‖∫ s : ℝ in Ioi 0, kapaevExteriorCircleKernel a ε ρ θ s * f s‖ₑ ^ (2 : ℕ)
      ∂angularMeasure) ≤
      2 * ENNReal.ofReal ((2 / min 1 (4 * ρ)) * Real.pi) ^ (2 : ℕ) *
        ∫⁻ s : ℝ in Ioi 0, ‖f s‖ₑ ^ (2 : ℕ) := by
  let F := fun p : AddCircle (1 : ℝ) × ℝ => kapaevExteriorCircleKernel a ε ρ p.1 p.2 * f p.2
  let G := fun θ => ∫ s : ℝ in Ioi 0, F (θ, s)
  have hF : Measurable F :=
    (measurable_kapaevExteriorCircleKernel a ε ρ).mul (hf.comp measurable_snd)
  have hG : Measurable G := hF.stronglyMeasurable.integral_prod_right'.measurable
  change (∫⁻ θ, ‖G θ‖ₑ ^ (2 : ℕ) ∂angularMeasure) ≤ _
  rw [angular_lintegral_split (hG.enorm.pow_const 2) (kapaevExteriorJunctionAngle hε)]
  have hn := kapaev_exterior_to_circle_half_lintegral_square (σ := -1) ha hε hρ (by norm_num) hf
  have hp := kapaev_exterior_to_circle_half_lintegral_square (σ := 1) ha hε hρ (by norm_num) hf
  let A := ENNReal.ofReal ((2 / min 1 (4 * ρ)) * Real.pi) ^ (2 : ℕ)
  let B := ∫⁻ s : ℝ in Ioi 0, ‖f s‖ₑ ^ (2 : ℕ)
  change (∫⁻ t : ℝ in positiveHalf,
    ‖G (kapaevExteriorJunctionHalfAngle hε (-1) t)‖ₑ ^ (2 : ℕ)) ≤ A * B at hn
  change (∫⁻ t : ℝ in positiveHalf,
    ‖G (kapaevExteriorJunctionHalfAngle hε 1 t)‖ₑ ^ (2 : ℕ)) ≤ A * B at hp
  have h := add_le_add hn hp
  simpa only [kapaevExteriorJunctionHalfAngle, neg_one_mul, one_mul, ← two_mul, mul_assoc, A, B]
    using h

private lemma enorm_add_sq_le (z w : ℂ) :
    ‖z + w‖ₑ ^ (2 : ℕ) ≤ 2 * (‖z‖ₑ ^ (2 : ℕ) + ‖w‖ₑ ^ (2 : ℕ)) := by
  have hp (x : ℂ) : ‖x‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (‖x‖ ^ (2 : ℕ)) := by
    rw [pow_two, pow_two, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  rw [hp, hp, hp, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) (2 : ℕ)
  nlinarith only [h, sq_nonneg (‖z‖ - ‖w‖)]

lemma norm_kapaevCircleExteriorKernel_le_radial {a ε ρ s : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) (hs : 0 < s) (θ : AddCircle (1 : ℝ)) :
    ‖kapaevCircleExteriorKernel a ε ρ s θ‖ ≤ 2 * ρ / s := by
  have h := kapaev_airyleft_matching_circle_junction_distance ha hε hρ.le
    (le_add_of_nonneg_right hs.le : ρ ≤ ρ + s) θ
  rw [add_sub_cancel_left] at h
  have hRadial : a / 2 * s ≤ ‖kapaevAiryScaledLeftRay a ε (ρ + s) -
      kapaevMatchingCircle a (a * ρ) θ‖ := by
    have hs' : s ≤ s + ρ * ‖kapaevAiryLeftHalfDirection ε ^ 2 - fourier 1 θ‖ :=
      le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul_of_nonneg_left hs' (by positivity)).trans h
  have hAngular : ‖fourier 1 θ‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  rw [kapaevCircleExteriorKernel, norm_div, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos ha hρ), hAngular, mul_one, norm_sub_rev]
  calc
    _ ≤ (a * ρ) / (a / 2 * s) := div_le_div_of_nonneg_left (by positivity) (by positivity) hRadial
    _ = _ := by field_simp [ha.ne', hs.ne']

set_option maxHeartbeats 800000 in
-- The exact two changes of variables and two restricted operator estimates share the same density.
/-- The normalized Cauchy integral from the whole matching circle into an entire
original exterior ray satisfies the literal uniform L² bound. -/
theorem kapaev_full_circle_to_exterior_lintegral_square {a ε ρ : ℝ} (ha : 0 < a)
    (hε : ε ^ 2 = 1) (hρ : 0 < ρ) {f : AddCircle (1 : ℝ) → ℂ}
    (hf : Measurable f) (hfInt : Integrable f angularMeasure) :
    (∫⁻ s : ℝ in Ioi 0, ‖∫ θ, kapaevCircleExteriorKernel a ε ρ s θ * f θ
      ∂angularMeasure‖ₑ ^ (2 : ℕ)) ≤
      2 * ENNReal.ofReal ((2 * ρ / min 1 (4 * ρ)) * Real.pi) ^ (2 : ℕ) *
        ∫⁻ θ, ‖f θ‖ₑ ^ (2 : ℕ) ∂angularMeasure := by
  let θ := kapaevExteriorJunctionHalfAngle hε
  let H := fun σ s => ∫ t : ℝ in positiveHalf,
    kapaevCircleExteriorKernel a ε ρ s (θ σ t) * f (θ σ t)
  have hK := measurable_kapaevCircleExteriorKernel a ε ρ
  have hH (σ : ℝ) : Measurable (H σ) := by
    have hθ : Measurable (θ σ) := (continuous_kapaevExteriorJunctionHalfAngle hε σ).measurable
    have hJ : Measurable (fun p : ℝ × ℝ =>
        kapaevCircleExteriorKernel a ε ρ p.1 (θ σ p.2) * f (θ σ p.2)) :=
      (hK.comp (measurable_fst.prodMk (hθ.comp measurable_snd))).mul
        (hf.comp (hθ.comp measurable_snd))
    exact hJ.stronglyMeasurable.integral_prod_right'.measurable
  have hEq (s : ℝ) (hs : 0 < s) :
      (∫ x, kapaevCircleExteriorKernel a ε ρ s x * f x ∂angularMeasure) = H (-1) s + H 1 s := by
    have hFm : Measurable (fun x => kapaevCircleExteriorKernel a ε ρ s x * f x) :=
      (hK.comp (measurable_const.prodMk measurable_id)).mul hf
    have hFi : Integrable (fun x => kapaevCircleExteriorKernel a ε ρ s x * f x) angularMeasure := by
      apply (hfInt.norm.const_mul (2 * ρ / s)).mono' hFm.stronglyMeasurable.aestronglyMeasurable
      exact .of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (norm_kapaevCircleExteriorKernel_le_radial ha hε hρ hs x) (norm_nonneg _)
    simpa only [H, θ, kapaevExteriorJunctionHalfAngle, neg_one_mul, one_mul] using
      angular_integral_split hFm hFi (kapaevExteriorJunctionAngle hε)
  have hn := kapaev_circle_half_to_exterior_lintegral_square (σ := -1) ha hε hρ (by norm_num)
    (hf.comp (continuous_kapaevExteriorJunctionHalfAngle hε (-1)).measurable)
  have hp := kapaev_circle_half_to_exterior_lintegral_square (σ := 1) ha hε hρ (by norm_num)
    (hf.comp (continuous_kapaevExteriorJunctionHalfAngle hε 1).measurable)
  let A := ENNReal.ofReal ((2 * ρ / min 1 (4 * ρ)) * Real.pi) ^ (2 : ℕ)
  calc
    _ ≤ ∫⁻ s : ℝ in Ioi 0, 2 * (‖H (-1) s‖ₑ ^ (2 : ℕ) + ‖H 1 s‖ₑ ^ (2 : ℕ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
      rw [hEq s hs]
      exact enorm_add_sq_le _ _
    _ = 2 * ((∫⁻ s : ℝ in Ioi 0, ‖H (-1) s‖ₑ ^ (2 : ℕ)) +
          ∫⁻ s : ℝ in Ioi 0, ‖H 1 s‖ₑ ^ (2 : ℕ)) := by
      have hN := (hH (-1)).enorm.pow_const 2
      have hP := (hH 1).enorm.pow_const 2
      have hSum : Measurable (fun s => ‖H (-1) s‖ₑ ^ (2 : ℕ) + ‖H 1 s‖ₑ ^ (2 : ℕ)) := hN.add hP
      rw [lintegral_const_mul 2 hSum, lintegral_add_left hN]
    _ ≤ 2 * (A * (∫⁻ t : ℝ in positiveHalf, ‖f (θ (-1) t)‖ₑ ^ (2 : ℕ)) +
          A * ∫⁻ t : ℝ in positiveHalf, ‖f (θ 1 t)‖ₑ ^ (2 : ℕ)) := by
      exact mul_le_mul_right (add_le_add hn hp) 2
    _ = _ := by
      rw [← mul_add, mul_assoc, angular_lintegral_split (hf.enorm.pow_const 2)
        (kapaevExteriorJunctionAngle hε)]
      simp only [θ, kapaevExteriorJunctionHalfAngle, neg_one_mul, one_mul, A]

end WP.Analysis.PainleveKapaevSaddleActual
