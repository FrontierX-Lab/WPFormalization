import Papers.WP.Proof.Probability.StandardWiener
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeLabelLifetimes
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteDilation
import Mathlib.MeasureTheory.Constructions.Pi

/-! The radial three-dimensional bridge realization of the unit-duration
Brownian excursion and the regularity needed by its finite-snake label law.
The representation uses Pitman's equations (0.3), (0.22) and (0.23). -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WithLp WP.Probability.Wiener
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

private def unitBridge (B : C(ℝ≥0, ℝ)) : C(ℝ, ℝ) :=
  let u (t : ℝ) : ℝ := projIcc 0 1 zero_le_one t
  ⟨fun t => B (u t).toNNReal - u t * B 1, by
    have hu : Continuous u := continuous_subtype_val.comp continuous_projIcc
    exact (B.continuous.comp (continuous_real_toNNReal.comp hu)).sub (hu.mul continuous_const)⟩

private theorem unitBridge_apply_of_mem (B : C(ℝ≥0, ℝ)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    unitBridge B t = B t.toNNReal - t * B 1 := by
  change B ((projIcc 0 1 zero_le_one t : ℝ).toNNReal) - (projIcc 0 1 zero_le_one t : ℝ) * B 1 = _
  rw [projIcc_of_mem zero_le_one ht]

/-- Euclidean norm of three independent standard bridges from 0 to 0,
the BES(3) bridge realization of the standard length-one excursion. -/
def excursionRadialBridge (B : Fin 3 → C(ℝ≥0, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => ‖(toLp 2 (fun i : Fin 3 => unitBridge (B i) t) : EuclideanSpace ℝ (Fin 3))‖,
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => (unitBridge (B i)).continuous)).norm⟩

/-- The exact coordinate readout of the native radial bridge on its duration. -/
theorem excursionRadialBridge_apply_of_mem (B : Fin 3 → C(ℝ≥0, ℝ)) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    excursionRadialBridge B t =
      ‖(toLp 2 (fun i : Fin 3 => B i t.toNNReal - t * B i 1) : EuclideanSpace ℝ (Fin 3))‖ := by
  change ‖(toLp 2 (fun i : Fin 3 => unitBridge (B i) t) : EuclideanSpace ℝ (Fin 3))‖ = _
  simp only [unitBridge_apply_of_mem _ ht]

theorem measurable_excursionRadialBridge : Measurable excursionRadialBridge := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let u : ℝ := projIcc 0 1 zero_le_one t
  have hCoord (i : Fin 3) : Measurable (fun B : Fin 3 → C(ℝ≥0, ℝ) => unitBridge (B i) t) := by
    change Measurable (fun B : Fin 3 → C(ℝ≥0, ℝ) => B i u.toNNReal - u * B i 1)
    exact ((ContinuousMap.measurable_eval u.toNNReal).comp (measurable_pi_apply i)).sub
      (measurable_const.mul ((ContinuousMap.measurable_eval 1).comp (measurable_pi_apply i)))
  exact (((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable).comp
    (measurable_pi_iff.mpr hCoord)).norm

private def threeWienerMeasure : Measure (Fin 3 → C(ℝ≥0, ℝ)) :=
  Measure.pi (fun _ : Fin 3 => standardWienerPathLaw.toMeasure)

private instance threeWienerMeasure_probability : IsProbabilityMeasure threeWienerMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin 3 => standardWienerPathLaw.toMeasure)))

/-- The probability law of the standard excursion in the radial-bridge
representation, on the same real-time lifetime space as the snake kernel. -/
def normalizedExcursionRadialBridgeLaw : ProbabilityMeasure C(ℝ, ℝ) :=
  ProbabilityMeasure.map ⟨threeWienerMeasure, inferInstance⟩ excursionRadialBridge

private theorem lipschitzWith_const_mul (a : ℝ) : LipschitzWith ‖a‖₊ (fun t : ℝ => a * t) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, le_refl]

private theorem holder_unitBridge (B : C(ℝ≥0, ℝ)) {K p : ℝ≥0} (hp : p ≤ 1)
    (hB : HolderOnWith K p B (Icc 0 1)) :
    ∃ C : ℝ≥0, HolderOnWith C p (unitBridge B) (Icc 0 1) := by
  have hW : HolderOnWith K p (fun t : ℝ => B t.toNNReal) (Icc 0 1) := by
    intro s hs t ht
    have h := hB.edist_le (x := s.toNNReal) (y := t.toNNReal)
      ⟨by positivity, by simpa using Real.toNNReal_mono hs.2⟩
      ⟨by positivity, by simpa using Real.toNNReal_mono ht.2⟩
    rw [← NNReal.isometry_coe.edist_eq, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ ht.1] at h
    exact h
  let slope := -(B 1)
  have hLin := HolderOnWith.of_le (D := 1) (s := p)
    (fun s hs t ht => by
      simpa only [edist_dist, ENNReal.coe_one, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (Real.dist_le_of_mem_Icc_01 hs ht))
    ((holderWith_one.mpr (lipschitzWith_const_mul slope)).holderOnWith (Icc 0 1))
    hp
  refine ⟨K + ‖slope‖₊ * (1 : ℝ≥0) ^ (1 - p : ℝ), ?_⟩
  intro s hs t ht
  have hFormula (u : ℝ) (hu : u ∈ Icc 0 1) : unitBridge B u = B u.toNNReal + slope * u := by
    rw [unitBridge_apply_of_mem B hu]
    dsimp [slope]
    ring
  rw [hFormula s hs, hFormula t ht, ENNReal.coe_add, add_mul]
  exact (edist_add_add_le ..).trans (add_le_add (hW.edist_le hs ht) (hLin.edist_le hs ht))

/-- A common coordinate Hölder exponent at most one is preserved by
the pinned bridge correction and the Euclidean norm. -/
theorem holderOnWith_excursionRadialBridge (B : Fin 3 → C(ℝ≥0, ℝ)) {p : ℝ≥0} (hp : p ≤ 1)
    (hB : ∀ i, ∃ K : ℝ≥0, HolderOnWith K p (B i) (Icc 0 1)) :
    ∃ C : ℝ≥0, HolderOnWith C p (excursionRadialBridge B) (Icc 0 1) := by
  choose K hK using fun i => holder_unitBridge (B i) hp (hB i).choose_spec
  let C := Finset.univ.sup K
  have hV : HolderOnWith C p (fun t : ℝ => fun i : Fin 3 => unitBridge (B i) t) (Icc 0 1) := by
    intro s hs t ht
    exact edist_pi_le_iff.mpr fun i =>
      ((hK i).mono_const (Finset.le_sup (f := K) (Finset.mem_univ i))).edist_le hs ht
  let L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  have hLip := lipschitzWith_one_norm.comp L.lipschitzWith
  have h := (holderWith_one.mpr hLip).comp_holderOnWith hV
  have hEq : (norm ∘ (L : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))) ∘
      (fun t i => unitBridge (B i) t) = (excursionRadialBridge B : ℝ → ℝ) := by
    funext t
    rfl
  rw [hEq] at h
  exact ⟨‖L‖₊ * C, by simpa only [one_mul, NNReal.coe_one, NNReal.rpow_one] using h⟩

/-- The sampled original radial excursions are nonnegative and Hölder on
the full duration with exponent one eighth. -/
private theorem ae_holder_excursionRadialBridge :
    ∀ᵐ B ∂threeWienerMeasure,
      (∀ t ∈ Icc 0 1, 0 ≤ excursionRadialBridge B t) ∧
      ∃ C : ℝ≥0, HolderOnWith C (1 / 8) (excursionRadialBridge B) (Icc 0 1) := by
  have hEach (i : Fin 3) : ∀ᵐ B ∂threeWienerMeasure,
      ∃ K : ℝ≥0, HolderOnWith K (1 / 8) (B i) (Icc 0 1) :=
    (measurePreserving_eval (fun _ : Fin 3 => standardWienerPathLaw.toMeasure) i).quasiMeasurePreserving.ae
      (ae_holder_standardWienerPathLaw 1)
  filter_upwards [ae_all_iff.mpr hEach] with B hB
  refine ⟨?_, holderOnWith_excursionRadialBridge B (div_le_self (by positivity) (by norm_num)) hB⟩
  intro t _
  change 0 ≤ ‖(toLp 2 (fun i : Fin 3 => unitBridge (B i) t) : EuclideanSpace ℝ (Fin 3))‖
  exact norm_nonneg _

/-- Almost every lifetime under the concrete unit excursion law can be
used directly in the actual Gaussian label kernel. -/
theorem ae_holder_normalizedExcursionRadialBridgeLaw :
    ∀ᵐ e : C(ℝ, ℝ) ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      (∀ t ∈ Icc 0 1, 0 ≤ e t) ∧ ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 1) :=
  (ae_map_iff measurable_excursionRadialBridge.aemeasurable (measurableSet_validFiniteSnakeLifetime 1)).mpr
    ae_holder_excursionRadialBridge

/-- The real-time representative of the length-one excursion has both
duration endpoints at zero under the original radial bridge law. -/
theorem ae_endpoints_normalizedExcursionRadialBridgeLaw :
    ∀ᵐ e : C(ℝ, ℝ) ∂normalizedExcursionRadialBridgeLaw.toMeasure, e 0 = 0 ∧ e 1 = 0 := by
  have hZero (i : Fin 3) : ∀ᵐ B ∂threeWienerMeasure, B i 0 = 0 :=
    (measurePreserving_eval (fun _ : Fin 3 => standardWienerPathLaw.toMeasure) i).quasiMeasurePreserving.ae
      coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
  refine (ae_map_iff measurable_excursionRadialBridge.aemeasurable
    ((measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 1) measurable_const))).mpr ?_
  filter_upwards [ae_all_iff.mpr hZero] with B hB
  have hFinish (t : ℝ) (h : ∀ i, unitBridge (B i) t = 0) : excursionRadialBridge B t = 0 := by
    have hV : (fun i : Fin 3 => unitBridge (B i) t) = 0 := funext h
    change ‖(toLp 2 (fun i : Fin 3 => unitBridge (B i) t) : EuclideanSpace ℝ (Fin 3))‖ = 0
    rw [hV, toLp_zero, norm_zero]
  constructor
  · apply hFinish
    intro i
    rw [unitBridge_apply_of_mem (B i) (by norm_num)]
    simpa using hB i
  · apply hFinish
    intro i
    rw [unitBridge_apply_of_mem (B i) (by norm_num)]
    simp

/-- Dilation of the original lifetime path by the paper's duration and amplitude scales. -/
def scaledRadialLifetime (Λ : ℝ) (e : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨dilatedPath (Λ ^ 4) (Λ ^ 2) e, continuous_dilatedPath (Λ ^ 4) (Λ ^ 2) e e.continuous⟩

theorem measurable_scaledRadialLifetime (Λ : ℝ) : Measurable (scaledRadialLifetime Λ) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    measurable_const.mul (ContinuousMap.measurable_eval (t / Λ ^ 4))

/-- The literal Curien–Le Gall dilation of the normalized excursion,
with time length `Λ ^ 4` and lifetime amplitude `Λ ^ 2`. -/
def scaledExcursionRadialBridgeLaw (Λ : ℝ) : ProbabilityMeasure C(ℝ, ℝ) :=
  normalizedExcursionRadialBridgeLaw.map (scaledRadialLifetime Λ)

private theorem scaledRadialLifetime_valid (Λ : ℝ) (hΛ : 0 < Λ) (e : C(ℝ, ℝ))
    (he : (∀ t ∈ Icc 0 1, 0 ≤ e t) ∧ ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 1)) :
    (∀ t ∈ Icc 0 (Λ ^ 4), 0 ≤ scaledRadialLifetime Λ e t) ∧
      ∃ K : ℝ≥0, HolderOnWith K (1 / 8) (scaledRadialLifetime Λ e) (Icc 0 (Λ ^ 4)) := by
  have hT : 0 < Λ ^ 4 := pow_pos hΛ 4
  let tUnit (t : ℝ) := t / Λ ^ 4
  have hUnit : MapsTo tUnit (Icc 0 (Λ ^ 4)) (Icc 0 1) := by
    intro t ht
    exact ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have hLip : LipschitzWith ‖(Λ ^ 4)⁻¹‖₊ tUnit := by
    simpa only [tUnit, div_eq_mul_inv, mul_comm] using lipschitzWith_const_mul (Λ ^ 4)⁻¹
  refine ⟨fun t ht => mul_nonneg (sq_nonneg _) (he.1 _ (hUnit ht)), ?_⟩
  obtain ⟨K, hK⟩ := he.2
  have hRescaleTime := hK.comp ((holderWith_one.mpr hLip).holderOnWith (Icc 0 (Λ ^ 4))) hUnit
  have hRescale := (holderWith_one.mpr (lipschitzWith_const_mul (Λ ^ 2))).comp_holderOnWith hRescaleTime
  have hFormula : (fun u : ℝ => Λ ^ 2 * u) ∘ (e ∘ tUnit) = (scaledRadialLifetime Λ e : ℝ → ℝ) := rfl
  rw [hFormula] at hRescale
  exact ⟨_, by simpa only [one_mul, mul_one] using hRescale⟩

/-- The nonnegative Hölder lifetime on the paper's dilated interval. -/
def scaleFiniteSnakeHolderLifetime (Λ : ℝ) (hΛ : 0 < Λ) (e : FiniteSnakeHolderLifetime 1) :
    FiniteSnakeHolderLifetime (Λ ^ 4) :=
  ⟨scaledRadialLifetime Λ e.val, scaledRadialLifetime_valid Λ hΛ e.val e.property⟩

/-- At the paper's dilated duration, the same sampled lifetime belongs to
the Borel domain of the original conditional Gaussian label kernel. -/
theorem ae_holder_scaledExcursionRadialBridgeLaw (Λ : ℝ) (hΛ : 0 < Λ) :
    ∀ᵐ e : C(ℝ, ℝ) ∂(scaledExcursionRadialBridgeLaw Λ).toMeasure,
      (∀ t ∈ Icc 0 (Λ ^ 4), 0 ≤ e t) ∧ ∃ K : ℝ≥0, HolderOnWith K (1 / 8) e (Icc 0 (Λ ^ 4)) := by
  refine (ae_map_iff (measurable_scaledRadialLifetime Λ).aemeasurable
    (measurableSet_validFiniteSnakeLifetime (Λ ^ 4))).mpr ?_
  filter_upwards [ae_holder_normalizedExcursionRadialBridgeLaw] with e he
  exact scaledRadialLifetime_valid Λ hΛ e he

end WP.V5.Brownian.TangentCoding
