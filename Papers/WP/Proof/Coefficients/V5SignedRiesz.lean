import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Tactic.Linarith

/-! Signed Riesz representation on a compact Hausdorff space.
The positive part of a continuous linear functional is constructed on the
positive cone and then extended by additivity to all continuous functions.
The positive representation theorem provides the two finite measures. -/

noncomputable section
set_option autoImplicit false
universe u
namespace WP.Task2.CoefficientsWindows
open MeasureTheory CompactlySupportedContinuousMap Set
open scoped Topology ENNReal CompactlySupported

variable {X : Type u} [TopologicalSpace X]

local instance instPosSMulMonoRealContinuousMap_wPFormalization : PosSMulMono ℝ C(X, ℝ) where
  smul_le_smul_of_nonneg_left := by
    intro a ha f g hfg x
    exact mul_le_mul_of_nonneg_left (hfg x) ha

variable [CompactSpace X]

/-- The positive part of a bounded linear functional on the nonnegative cone. -/
private def coneValue (Λ : C(X, ℝ) →L[ℝ] ℝ) (f : C(X, ℝ)) : ℝ :=
  sSup (Λ '' Icc 0 f)

private lemma coneValue_bdd (Λ : C(X, ℝ) →L[ℝ] ℝ) (f : C(X, ℝ)) :
    BddAbove (Λ '' Icc 0 f) := by
  refine ⟨‖Λ‖ * ‖f‖, ?_⟩
  rintro _ ⟨g, ⟨hg, hgf⟩, rfl⟩
  have hnorm : ‖g‖ ≤ ‖f‖ := by
    refine (ContinuousMap.norm_le g (norm_nonneg f)).2 fun x => ?_
    have hgx : 0 ≤ g x := hg x
    have hgfx : g x ≤ f x := hgf x
    rw [Real.norm_eq_abs, abs_of_nonneg hgx]
    exact hgfx.trans ((le_abs_self (f x)).trans (f.norm_coe_le_norm x))
  exact (le_abs_self _).trans ((Λ.le_opNorm g).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg Λ)))

omit [CompactSpace X] in
private lemma coneValue_nonempty (Λ : C(X, ℝ) →L[ℝ] ℝ) {f : C(X, ℝ)} (hf : 0 ≤ f) :
    (Λ '' Icc 0 f).Nonempty :=
  ⟨Λ 0, ⟨0, ⟨le_rfl, hf⟩, rfl⟩⟩

private lemma le_coneValue (Λ : C(X, ℝ) →L[ℝ] ℝ) {f g : C(X, ℝ)}
    (hg : 0 ≤ g) (hgf : g ≤ f) : Λ g ≤ coneValue Λ f :=
  le_csSup (coneValue_bdd Λ f) ⟨g, ⟨hg, hgf⟩, rfl⟩

omit [CompactSpace X] in
private lemma coneValue_zero (Λ : C(X, ℝ) →L[ℝ] ℝ) : coneValue Λ 0 = 0 := by
  simp [coneValue]

private lemma coneValue_add (Λ : C(X, ℝ) →L[ℝ] ℝ) {f g : C(X, ℝ)}
    (hf : 0 ≤ f) (hg : 0 ≤ g) : coneValue Λ (f + g) = coneValue Λ f + coneValue Λ g := by
  apply le_antisymm
  · refine csSup_le (coneValue_nonempty Λ (add_nonneg hf hg)) ?_
    rintro _ ⟨h, ⟨hh, hhfg⟩, rfl⟩
    have h₁ : 0 ≤ h ⊓ f := le_inf hh hf
    have h₂ : 0 ≤ h - (h ⊓ f) := sub_nonneg.mpr inf_le_left
    have h₂g : h - (h ⊓ f) ≤ g := by
      intro x
      have hhx := hhfg x
      have hgx : 0 ≤ g x := hg x
      change h x ≤ f x + g x at hhx
      change h x - min (h x) (f x) ≤ g x
      rcases le_total (h x) (f x) with hle | hle
      · rw [min_eq_left hle, sub_self]
        exact hgx
      · rw [min_eq_right hle]
        linarith
    calc
      Λ h = Λ (h ⊓ f) + Λ (h - h ⊓ f) := by simp
      _ ≤ coneValue Λ f + coneValue Λ g :=
        add_le_add (le_coneValue Λ h₁ inf_le_right) (le_coneValue Λ h₂ h₂g)
  · have haux (k : C(X, ℝ)) (hk : 0 ≤ k) (hkg : k ≤ g) :
        coneValue Λ f ≤ coneValue Λ (f + g) - Λ k := by
      refine csSup_le (coneValue_nonempty Λ hf) ?_
      rintro _ ⟨h, ⟨hh, hhf⟩, rfl⟩
      apply le_sub_iff_add_le.mpr
      rw [← map_add]
      exact le_coneValue Λ (add_nonneg hh hk) (add_le_add hhf hkg)
    rw [add_comm]
    apply le_sub_iff_add_le.mp
    refine csSup_le (coneValue_nonempty Λ hg) ?_
    rintro _ ⟨k, ⟨hk, hkg⟩, rfl⟩
    linarith [haux k hk hkg]

private lemma coneValue_smul_nonneg (Λ : C(X, ℝ) →L[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a)
    {f : C(X, ℝ)} (hf : 0 ≤ f) : coneValue Λ (a • f) = a * coneValue Λ f := by
  rcases ha.eq_or_lt with ha | ha
  · simp [← ha, coneValue_zero]
  apply le_antisymm
  · refine csSup_le (coneValue_nonempty Λ (smul_nonneg ha.le hf)) ?_
    rintro _ ⟨g, ⟨hg, hgf⟩, rfl⟩
    have hg' : 0 ≤ a⁻¹ • g := smul_nonneg (inv_nonneg.mpr ha.le) hg
    have hgf' : a⁻¹ • g ≤ f := by
      have h := smul_le_smul_of_nonneg_left hgf (inv_nonneg.mpr ha.le)
      simpa [smul_smul, ha.ne'] using h
    have he := mul_le_mul_of_nonneg_left (le_coneValue Λ hg' hgf') ha.le
    simpa [map_smul, smul_eq_mul, ← mul_assoc, ha.ne'] using he
  · rw [mul_comm]
    apply (le_div_iff₀ ha).mp
    refine csSup_le (coneValue_nonempty Λ hf) ?_
    rintro _ ⟨g, ⟨hg, hgf⟩, rfl⟩
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    exact le_coneValue Λ (smul_nonneg ha.le hg) (smul_le_smul_of_nonneg_left hgf ha.le)

private def positiveValue (Λ : C(X, ℝ) →L[ℝ] ℝ) (f : C(X, ℝ)) : ℝ :=
  coneValue Λ (f ⊔ 0) - coneValue Λ (-f ⊔ 0)

private lemma positiveValue_sub (Λ : C(X, ℝ) →L[ℝ] ℝ) {f p q : C(X, ℝ)}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : f = p - q) :
    positiveValue Λ f = coneValue Λ p - coneValue Λ q := by
  have hd : (f ⊔ 0) - (-f ⊔ 0) = f := posPart_sub_negPart f
  have he : (f ⊔ 0) + q = p + (-f ⊔ 0) := by
    exact sub_eq_sub_iff_add_eq_add.mp (hd.trans hf)
  have h := congrArg (coneValue Λ) he
  rw [coneValue_add Λ le_sup_right hq, coneValue_add Λ hp le_sup_right] at h
  unfold positiveValue
  linarith

private lemma positiveValue_eq (Λ : C(X, ℝ) →L[ℝ] ℝ) {f : C(X, ℝ)} (hf : 0 ≤ f) :
    positiveValue Λ f = coneValue Λ f := by
  rw [positiveValue_sub Λ hf (le_refl 0) (sub_zero _).symm, coneValue_zero, sub_zero]

omit [CompactSpace X] in
private lemma continuous_parts_sub (f : C(X, ℝ)) : (f ⊔ 0) - (-f ⊔ 0) = f :=
  posPart_sub_negPart f

private def positiveLinearPart (Λ : C(X, ℝ) →L[ℝ] ℝ) : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun := positiveValue Λ
  map_add' f g := by
    have h : f + g = ((f ⊔ 0) + (g ⊔ 0)) - ((-f ⊔ 0) + (-g ⊔ 0)) := by
      rw [← sub_add_sub_comm, continuous_parts_sub, continuous_parts_sub]
    rw [positiveValue_sub Λ (add_nonneg le_sup_right le_sup_right)
      (add_nonneg le_sup_right le_sup_right) h, coneValue_add Λ le_sup_right le_sup_right,
      coneValue_add Λ le_sup_right le_sup_right]
    unfold positiveValue
    abel
  map_smul' a f := by
    change positiveValue Λ (a • f) = a * positiveValue Λ f
    rcases le_total 0 a with ha | ha
    · have h : a • f = a • (f ⊔ 0) - a • (-f ⊔ 0) := by
        rw [← smul_sub, continuous_parts_sub f]
      rw [positiveValue_sub Λ (smul_nonneg ha le_sup_right) (smul_nonneg ha le_sup_right) h,
        coneValue_smul_nonneg Λ ha le_sup_right, coneValue_smul_nonneg Λ ha le_sup_right]
      exact (mul_sub _ _ _).symm
    · have h : a • f = (-a) • (-f ⊔ 0) - (-a) • (f ⊔ 0) := by
        rw [neg_smul, neg_smul, neg_sub_neg, ← smul_sub, continuous_parts_sub f]
      have ha' := neg_nonneg.mpr ha
      rw [positiveValue_sub Λ (smul_nonneg ha' le_sup_right) (smul_nonneg ha' le_sup_right) h,
        coneValue_smul_nonneg Λ ha' le_sup_right, coneValue_smul_nonneg Λ ha' le_sup_right]
      unfold positiveValue
      ring

private lemma positiveLinearPart_apply (Λ : C(X, ℝ) →L[ℝ] ℝ) {f : C(X, ℝ)}
    (hf : 0 ≤ f) : positiveLinearPart Λ f = coneValue Λ f :=
  positiveValue_eq Λ hf

private def compactTestToContinuous : C_c(X, ℝ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := f.toContinuousMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def compactTestPositive (Λ : C(X, ℝ) →L[ℝ] ℝ) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toLinearMap := (positiveLinearPart Λ).comp compactTestToContinuous
  monotone' := (monotone_iff_map_nonneg ((positiveLinearPart Λ).comp
    compactTestToContinuous)).mpr fun f hf => by
    have h : 0 ≤ compactTestToContinuous f := fun x => CompactlySupportedContinuousMap.le_def.mp hf x
    change 0 ≤ positiveLinearPart Λ (compactTestToContinuous f)
    rw [positiveLinearPart_apply Λ h, ← map_zero Λ]
    exact le_coneValue Λ le_rfl h

private def compactTestNegative (Λ : C(X, ℝ) →L[ℝ] ℝ) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toLinearMap := (positiveLinearPart Λ - Λ.toLinearMap).comp compactTestToContinuous
  monotone' := (monotone_iff_map_nonneg ((positiveLinearPart Λ - Λ.toLinearMap).comp
    compactTestToContinuous)).mpr fun f hf => by
    have h : 0 ≤ compactTestToContinuous f := fun x => CompactlySupportedContinuousMap.le_def.mp hf x
    change 0 ≤ positiveLinearPart Λ (compactTestToContinuous f) -
      Λ (compactTestToContinuous f)
    rw [positiveLinearPart_apply Λ h, sub_nonneg]
    exact le_coneValue Λ h le_rfl

private lemma compactTest_pos_sub_neg (Λ : C(X, ℝ) →L[ℝ] ℝ) (f : C(X, ℝ)) :
    compactTestPositive Λ (continuousMapEquiv f) - compactTestNegative Λ (continuousMapEquiv f) =
      Λ f := by
  change positiveLinearPart Λ f - (positiveLinearPart Λ f - Λ f) = Λ f
  abel


variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] in
private theorem regular_of_le_finite_regular {μ ν : Measure X} [IsFiniteMeasure μ] [μ.Regular]
    [IsFiniteMeasure ν] (hle : ν ≤ μ) : ν.Regular := by
  let : ν.InnerRegular := ⟨by
    intro A hA r hr
    obtain ⟨K, hKA, hK, hsmall⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ A)
      (tsub_pos_of_lt hr).ne'
    refine ⟨K, hKA, hK, ?_⟩
    by_contra! hKr
    have hνsmall := (hle (A \ K)).trans_lt hsmall
    rw [measure_sdiff hKA hK.measurableSet.nullMeasurableSet (measure_ne_top ν K)] at hνsmall
    exact (not_lt_of_ge (tsub_le_tsub_left hKr _)) hνsmall⟩
  infer_instance

/-- Integration of a real function against a genuine signed measure. -/
def signedJordanIntegral {X : Type u} [MeasurableSpace X]
    (μ : SignedMeasure X) (f : X → ℝ) : ℝ :=
  (∫ x, f x ∂μ.toJordanDecomposition.posPart) -
    ∫ x, f x ∂μ.toJordanDecomposition.negPart

omit [T2Space X] in
private theorem continuous_signedIntegrable (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    μ.toSignedMeasure.Integrable (fun x => f x) := by
  change Integrable (fun x => f x) μ.toSignedMeasure.variation
  rw [Measure.variation_toSignedMeasure]
  exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [T2Space X] in
private theorem jordanIntegral_eq_integral (s : SignedMeasure X) (f : C(X, ℝ)) :
    signedJordanIntegral s f = ∫ᵛ x, f x ∂<•s := by
  have h := congrArg (fun u : SignedMeasure X => ∫ᵛ x, f x ∂<•u)
    s.toSignedMeasure_toJordanDecomposition
  change (∫ᵛ x, f x ∂<•(s.toJordanDecomposition.posPart.toSignedMeasure -
    s.toJordanDecomposition.negPart.toSignedMeasure)) = _ at h
  rw [VectorMeasure.integral_sub_vectorMeasure (continuous_signedIntegrable _ f)
    (continuous_signedIntegrable _ f), VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure] at h
  exact h

omit [CompactSpace X] in
private theorem regular_jordan_pos (s : SignedMeasure X) [s.totalVariation.Regular] :
    s.toJordanDecomposition.posPart.Regular :=
  regular_of_le_finite_regular (μ := s.totalVariation) (Measure.le_iff.2 fun A hA => by
    rw [SignedMeasure.totalVariation, Measure.add_apply _ _ A]
    exact le_self_add)

omit [CompactSpace X] in
private theorem regular_jordan_neg (s : SignedMeasure X) [s.totalVariation.Regular] :
    s.toJordanDecomposition.negPart.Regular :=
  regular_of_le_finite_regular (μ := s.totalVariation) (Measure.le_iff.2 fun A hA => by
    rw [SignedMeasure.totalVariation, Measure.add_apply _ _ A]
    exact le_add_self)

private theorem signedMeasure_ext_compact (s t : SignedMeasure X)
    [s.totalVariation.Regular] [t.totalVariation.Regular]
    (h : ∀ f : C(X, ℝ), signedJordanIntegral s f = signedJordanIntegral t f) : s = t := by
  let := regular_jordan_pos s
  let := regular_jordan_neg s
  let := regular_jordan_pos t
  let := regular_jordan_neg t
  have hsum : s.toJordanDecomposition.posPart + t.toJordanDecomposition.negPart =
      t.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro F
    have hInt (μ : Measure X) [IsFiniteMeasure μ] : Integrable (fun x => F x) μ := by
      simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap] using
        F.continuous.integrable_of_hasCompactSupport (μ := μ) F.hasCompactSupport
    have he := h F.toContinuousMap
    change (∫ x, F x ∂s.toJordanDecomposition.posPart) -
      (∫ x, F x ∂s.toJordanDecomposition.negPart) =
      (∫ x, F x ∂t.toJordanDecomposition.posPart) -
      (∫ x, F x ∂t.toJordanDecomposition.negPart) at he
    rw [integral_add_measure (hInt _) (hInt _), integral_add_measure (hInt _) (hInt _)]
    linarith
  ext A hA
  have he := congrArg (fun μ : Measure X => μ.real A) hsum
  rw [measureReal_add_apply, measureReal_add_apply] at he
  have hs := s.apply_eq_posPart_real_sub_negPart_real hA
  have ht := t.apply_eq_posPart_real_sub_negPart_real hA
  linarith

/-- The signed Riesz representation is obtained from the two positive parts
of the continuous functional and their finite Radon measures. -/
theorem signed_riesz_representation_proved (Λ : C(X, ℝ) →L[ℝ] ℝ) :
    ∃! s : SignedMeasure X, s.totalVariation.Regular ∧
      ∀ f : C(X, ℝ), signedJordanIntegral s f = Λ f := by
  let μ := RealRMK.rieszMeasure (compactTestPositive Λ)
  let ν := RealRMK.rieszMeasure (compactTestNegative Λ)
  let : μ.Regular := inferInstanceAs (RealRMK.rieszMeasure (compactTestPositive Λ)).Regular
  let : ν.Regular := inferInstanceAs (RealRMK.rieszMeasure (compactTestNegative Λ)).Regular
  let s := μ.toSignedMeasure - ν.toSignedMeasure
  have hreg : s.totalVariation.Regular := by
    have hle : s.totalVariation ≤ μ + ν := by
      rw [SignedMeasure.totalVariation_eq_variation]
      change (μ.toSignedMeasure - ν.toSignedMeasure).variation ≤ μ + ν
      simpa only [Measure.variation_toSignedMeasure] using
        (VectorMeasure.variation_sub_le (μ := μ.toSignedMeasure) (ν := ν.toSignedMeasure))
    exact regular_of_le_finite_regular hle
  have hpair : ∀ f : C(X, ℝ), signedJordanIntegral s f = Λ f := by
    intro f
    rw [jordanIntegral_eq_integral]
    change ∫ᵛ x, f x ∂<•(μ.toSignedMeasure - ν.toSignedMeasure) = Λ f
    rw [VectorMeasure.integral_sub_vectorMeasure (continuous_signedIntegrable μ f)
      (continuous_signedIntegrable ν f), VectorMeasure.integral_toSignedMeasure,
      VectorMeasure.integral_toSignedMeasure]
    let F : C_c(X, ℝ) := continuousMapEquiv f
    change (∫ x, F x ∂μ) - ∫ x, F x ∂ν = Λ f
    rw [RealRMK.integral_rieszMeasure (compactTestPositive Λ) F,
      RealRMK.integral_rieszMeasure (compactTestNegative Λ) F]
    exact compactTest_pos_sub_neg Λ f
  refine ⟨s, ⟨hreg, hpair⟩, ?_⟩
  intro t ht
  let := ht.1
  let := hreg
  exact signedMeasure_ext_compact t s fun f => (ht.2 f).trans (hpair f).symm

end WP.Task2.CoefficientsWindows
