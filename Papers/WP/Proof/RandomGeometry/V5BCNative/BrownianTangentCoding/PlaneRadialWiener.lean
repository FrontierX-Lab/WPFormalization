import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionRadialBridge

/-! The two independent BES(3) branches used in the original plane code.
Each branch is the Euclidean norm of three independent standard Wiener
coordinates, anchored at zero on the whole sample space. -/

noncomputable section

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory WithLp WP.Probability.Wiener
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

abbrev RadialWienerCoordinates := Fin 3 → C(ℝ≥0, ℝ)

/-- The actual three independent one-dimensional Wiener path laws. -/
def radialWienerCoordinatesLaw : Measure RadialWienerCoordinates :=
  Measure.pi (fun _ : Fin 3 => standardWienerPathLaw.toMeasure)

instance : IsProbabilityMeasure radialWienerCoordinatesLaw :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi (fun _ : Fin 3 => standardWienerPathLaw.toMeasure)))

/-- The BES(3) radius on the literal Wiener product. The subtraction
makes the anchor exact at every sample and vanishes almost surely. -/
def radialWiener (B : RadialWienerCoordinates) : C(ℝ≥0, ℝ) :=
  ⟨fun t => ‖(toLp 2 (fun i : Fin 3 => B i t - B i 0) : EuclideanSpace ℝ (Fin 3))‖,
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_pi fun i => (B i).continuous.sub continuous_const)).norm⟩

theorem radialWiener_nonneg (B : RadialWienerCoordinates) (t : ℝ≥0) :
    0 ≤ radialWiener B t := by
  change 0 ≤ ‖(toLp 2 (fun i : Fin 3 => B i t - B i 0) : EuclideanSpace ℝ (Fin 3))‖
  exact norm_nonneg _

@[simp] theorem radialWiener_zero (B : RadialWienerCoordinates) :
    radialWiener B 0 = 0 := by
  change ‖(toLp 2 (fun i : Fin 3 => B i 0 - B i 0) : EuclideanSpace ℝ (Fin 3))‖ = 0
  have hz : (fun i : Fin 3 => B i 0 - B i 0) = 0 := by
    funext i
    exact sub_self _
  rw [hz, toLp_zero, norm_zero]

theorem measurable_radialWiener : Measurable radialWiener := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hEval (i : Fin 3) (s : ℝ≥0) :
      Measurable (fun B : RadialWienerCoordinates => B i s) :=
    (ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)
  exact (((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable).comp
    (measurable_pi_iff.mpr fun i => (hEval i t).sub (hEval i 0))).norm

theorem ae_radialWiener_eq_norm :
    ∀ᵐ B ∂radialWienerCoordinatesLaw, ∀ t : ℝ≥0, radialWiener B t =
      ‖(toLp 2 (fun i : Fin 3 => B i t) : EuclideanSpace ℝ (Fin 3))‖ := by
  have hZero (i : Fin 3) : ∀ᵐ B ∂radialWienerCoordinatesLaw, B i 0 = 0 :=
    (measurePreserving_eval (fun _ : Fin 3 => standardWienerPathLaw.toMeasure) i).quasiMeasurePreserving.ae
      coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero
  filter_upwards [ae_all_iff.mpr hZero] with B hB
  intro t
  change ‖(toLp 2 (fun i : Fin 3 => B i t - B i 0) : EuclideanSpace ℝ (Fin 3))‖ = _
  simp only [hB, sub_zero]

private theorem holder_radialWiener (B : RadialWienerCoordinates) (M : ℝ≥0)
    (hB : ∀ i, ∃ K : ℝ≥0, HolderOnWith K (1 / 8) (B i) (Icc 0 M)) :
    ∃ C : ℝ≥0, HolderOnWith C (1 / 8) (radialWiener B) (Icc 0 M) := by
  choose K hK using hB
  let C := Finset.univ.sup K
  have hV : HolderOnWith C (1 / 8)
      (fun t : ℝ≥0 => fun i : Fin 3 => B i t - B i 0) (Icc 0 M) := by
    intro s hs t ht
    exact edist_pi_le_iff.mpr fun i => by
      rw [edist_dist, dist_sub_right, ← edist_dist]
      exact ((hK i).mono_const (Finset.le_sup (f := K) (Finset.mem_univ i))).edist_le hs ht
  let L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  have hLip := lipschitzWith_one_norm.comp L.lipschitzWith
  have h := (holderWith_one.mpr hLip).comp_holderOnWith hV
  have hEq : (norm ∘ (L : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))) ∘
      (fun t i => B i t - B i 0) = (radialWiener B : ℝ≥0 → ℝ) := by
    funext t
    rfl
  rw [hEq] at h
  exact ⟨‖L‖₊ * C, by simpa only [one_mul, NNReal.coe_one, NNReal.rpow_one] using h⟩

theorem ae_holder_radialWiener (M : ℝ≥0) :
    ∀ᵐ B ∂radialWienerCoordinatesLaw,
      ∃ C : ℝ≥0, HolderOnWith C (1 / 8) (radialWiener B) (Icc 0 M) := by
  have hEach (i : Fin 3) : ∀ᵐ B ∂radialWienerCoordinatesLaw,
      ∃ K : ℝ≥0, HolderOnWith K (1 / 8) (B i) (Icc 0 M) :=
    (measurePreserving_eval (fun _ : Fin 3 => standardWienerPathLaw.toMeasure) i).quasiMeasurePreserving.ae
      (ae_holder_standardWienerPathLaw M)
  exact (ae_all_iff.mpr hEach).mono fun B hB => holder_radialWiener B M hB

/-- Use the first independent BES(3) branch to the right of zero and
the second one to the left, in reversed time. -/
def planeRadialWiener (b : RadialWienerCoordinates × RadialWienerCoordinates) : C(ℝ, ℝ) :=
  ⟨fun t => radialWiener b.1 t.toNNReal + radialWiener b.2 (-t).toNNReal,
    ((radialWiener b.1).continuous.comp continuous_real_toNNReal).add
      ((radialWiener b.2).continuous.comp (continuous_real_toNNReal.comp continuous_neg))⟩

theorem planeRadialWiener_nonneg (b : RadialWienerCoordinates × RadialWienerCoordinates) (t : ℝ) :
    0 ≤ planeRadialWiener b t :=
  add_nonneg (radialWiener_nonneg _ _) (radialWiener_nonneg _ _)

theorem planeRadialWiener_right (b : RadialWienerCoordinates × RadialWienerCoordinates)
    {t : ℝ} (ht : 0 ≤ t) : planeRadialWiener b t = radialWiener b.1 t.toNNReal := by
  change radialWiener b.1 t.toNNReal + radialWiener b.2 (-t).toNNReal = _
  rw [Real.toNNReal_of_nonpos (neg_nonpos.mpr ht), radialWiener_zero, add_zero]

theorem planeRadialWiener_left (b : RadialWienerCoordinates × RadialWienerCoordinates)
    {t : ℝ} (ht : t ≤ 0) : planeRadialWiener b t = radialWiener b.2 (-t).toNNReal := by
  change radialWiener b.1 t.toNNReal + radialWiener b.2 (-t).toNNReal = _
  rw [Real.toNNReal_of_nonpos ht, radialWiener_zero, zero_add]

theorem measurable_planeRadialWiener : Measurable planeRadialWiener := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (((ContinuousMap.measurable_eval t.toNNReal).comp measurable_radialWiener).comp
    measurable_fst).add
    (((ContinuousMap.measurable_eval (-t).toNNReal).comp measurable_radialWiener).comp measurable_snd)

/-- CLG's original two-sided lifetime distribution in continuous
real-time coordinates. Both independent branches are standard BES(3). -/
def planeRadialWienerLaw : ProbabilityMeasure C(ℝ, ℝ) :=
  ProbabilityMeasure.map
    (⟨radialWienerCoordinatesLaw.prod radialWienerCoordinatesLaw, inferInstance⟩ :
      ProbabilityMeasure (RadialWienerCoordinates × RadialWienerCoordinates)) planeRadialWiener

end WP.V5.Brownian.TangentCoding
