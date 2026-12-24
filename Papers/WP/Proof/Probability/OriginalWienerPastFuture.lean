import Papers.WP.Proof.Probability.StandardWiener
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.GaussianWindowLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWienerCanonical
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The Brownian past and entire increment future separate on the
canonical three-coordinate Wiener product used by the radial process. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory WP.V5.Brownian.TangentCoding
open scoped NNReal

namespace WP.Probability.Wiener

private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure

/-- The original compact past, including its terminal observation. -/
def wienerPast (s : ℝ≥0) (w : WienerPath) : C(Iic s, ℝ) :=
  ⟨fun t => w t.val, w.continuous.comp continuous_subtype_val⟩

/-- The original future, based at the actual observation at the cut time. -/
def wienerFuture (s : ℝ≥0) (w : WienerPath) : WienerPath :=
  ⟨fun t => w (s+t)-w s, by fun_prop⟩

theorem measurable_wienerPast (s : ℝ≥0) : Measurable (wienerPast s) := by
  let _ : CompactSpace (Iic s) := isCompact_iff_compactSpace.mp (by
    rw [show Iic s = Icc 0 s by ext t; simp [zero_le]]
    exact isCompact_Icc)
  exact ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval t.val

theorem measurable_wienerFuture (s : ℝ≥0) : Measurable (wienerFuture s) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval (s+t)).sub (ContinuousMap.measurable_eval s)

private theorem continuousPath_comap_eq (J : Type) [TopologicalSpace J]
    [SecondCountableTopology J] [LocallyCompactSpace J] :
    MeasurableSpace.comap (fun f : C(J, ℝ) => (f : J → ℝ)) inferInstance =
      (inferInstance : MeasurableSpace C(J, ℝ)) := by
  let E (f : C(J, ℝ)) : J → ℝ := f
  have hE : Measurable E := measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval t
  apply le_antisymm hE.comap_le
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  refine iSup_le fun t => ?_
  change MeasurableSpace.comap ((fun f : J → ℝ => f t) ∘ E) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le

/-- The whole future path has the original Wiener law. -/
theorem standardWienerPathLaw_map_future (s : ℝ≥0) : W.map (wienerFuture s) = W := by
  let B := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  let B' := B.shift s
  refine (gaussian_continuous_readout_law_eq _ _ (wienerFuture s) id
    (measurable_wienerFuture s) measurable_id B'.isGaussianProcess B.isGaussianProcess ?_ ?_).trans
      Measure.map_id
  · intro t
    exact (B'.integral_eval t).trans (B.integral_eval t).symm
  · intro u v
    exact (B'.covariance_fun_eval u v).trans (B.covariance_fun_eval u v).symm

/-- On the same original Brownian path, the compact past and entire
shifted future are independent as Borel continuous paths. -/
theorem indepFun_wienerPast_future (s : ℝ≥0) : IndepFun (wienerPast s) (wienerFuture s) W := by
  let _ : CompactSpace (Iic s) := isCompact_iff_compactSpace.mp (by
    rw [show Iic s = Icc 0 s by ext t; simp [zero_le]]
    exact isCompact_Icc)
  let E₁ (w : C(Iic s,ℝ)) := (w : Iic s → ℝ)
  let E₂ (w : WienerPath) := (w : ℝ≥0 → ℝ)
  have hRaw := (coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.indepFun_shift s).symm
  change IndepFun (E₁ ∘ wienerPast s) (E₂ ∘ wienerFuture s) W at hRaw
  rw [IndepFun_iff_Indep] at hRaw ⊢
  simpa only [← MeasurableSpace.comap_comp, E₁, E₂, continuousPath_comap_eq] using hRaw

/-- Past and future of the original independent coordinate paths on one sample. -/
theorem original_radialWiener_past_future (s : ℝ≥0) :
    radialWienerCoordinatesLaw.map
      (fun B => ((fun i => wienerPast s (B i)), (fun i => wienerFuture s (B i)))) =
      (radialWienerCoordinatesLaw.map (fun B i => wienerPast s (B i))).prod radialWienerCoordinatesLaw := by
  let V := W.map (wienerPast s)
  let F (w : WienerPath) := (wienerPast s w, wienerFuture s w)
  have hF : Measurable F := (measurable_wienerPast s).prodMk (measurable_wienerFuture s)
  have hLaw : W.map F = V.prod W := by
    rw [(indepFun_wienerPast_future s).map_prod_eq_prod_map_map
      (measurable_wienerPast s).aemeasurable (measurable_wienerFuture s).aemeasurable,
      standardWienerPathLaw_map_future]
  let A := MeasurableEquiv.arrowProdEquivProdArrow C(Iic s,ℝ) WienerPath (Fin 3)
  let Q (B : RadialWienerCoordinates) (i : Fin 3) := F (B i)
  have hQ : Measurable Q := measurable_pi_iff.mpr fun i => hF.comp (measurable_pi_apply i)
  have hMQ : radialWienerCoordinatesLaw.map Q = Measure.pi (fun _ : Fin 3 => V.prod W) := by
    unfold radialWienerCoordinatesLaw
    rw [Measure.pi_map_pi (f := fun _ : Fin 3 => F) (fun _ => hF.aemeasurable)]
    simp only [hLaw]
  have hV : IsProbabilityMeasure V :=
    (Measure.isProbabilityMeasure_map_iff (measurable_wienerPast s).aemeasurable).2 inferInstance
  have hA : (Measure.pi (fun _ : Fin 3 => V.prod W)).map A =
      (Measure.pi (fun _ : Fin 3 => V)).prod radialWienerCoordinatesLaw :=
    (measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ : Fin 3 => V)
      (fun _ : Fin 3 => W)).map_eq
  have hP : radialWienerCoordinatesLaw.map (fun B i => wienerPast s (B i)) =
      Measure.pi (fun _ : Fin 3 => V) := by
    unfold radialWienerCoordinatesLaw
    rw [Measure.pi_map_pi (f := fun _ : Fin 3 => wienerPast s)
      (fun _ => (measurable_wienerPast s).aemeasurable)]
  change radialWienerCoordinatesLaw.map (A ∘ Q) = _
  rw [← Measure.map_map A.measurable hQ, hMQ, hA, hP]

end WP.Probability.Wiener
