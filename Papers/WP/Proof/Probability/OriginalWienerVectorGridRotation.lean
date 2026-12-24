import Papers.WP.Proof.Probability.OriginalWienerVectorRotationReduction
import Papers.WP.Proof.Probability.OriginalWienerVectorGridIncrements
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Candidate for rotation of actual finite vector observations. The
fixed-time isotropy input has an existing proof in
GaussianRadialWiener.gaussianWienerVector_map_isometry. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped NNReal

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev P := radialWienerCoordinatesLaw
private abbrev W := standardWienerPathLaw.toMeasure

private def vectorGridValues {n : ℕ} (τ : Fin (n+1) → ℝ≥0)
    (B : RadialWienerCoordinates) (i : Fin (n+1)) : R3 :=
  toLp 2 (fun j => B j (τ i))

private theorem measurable_vectorGridValues {n : ℕ} (τ : Fin (n+1) → ℝ≥0) :
    Measurable (vectorGridValues τ) :=
  measurable_pi_iff.mpr fun i => (PiLp.continuous_toLp _ _).measurable.comp
    (measurable_pi_iff.mpr fun j => (ContinuousMap.measurable_eval (τ i)).comp (measurable_pi_apply j))

private def splitVectorGrid {n : ℕ} (f : Fin (n+1) → R3) : R3 × (Fin n → R3) :=
  (f 0,fun i => f i.succ-f i.castSucc)

private theorem splitVectorGrid_injective {n : ℕ} :
    Function.Injective (@splitVectorGrid n) := by
  intro f g h
  funext i
  induction i using Fin.induction with
  | zero => exact congrArg Prod.fst h
  | succ i hi =>
    have hStep : f i.succ-f i.castSucc = g i.succ-g i.castSucc :=
      congrFun (congrArg Prod.snd h) i
    rw [hi] at hStep
    simpa using congrArg (fun v : R3 => v+g i.castSucc) hStep

private theorem continuous_splitVectorGrid {n : ℕ} : Continuous (@splitVectorGrid n) :=
  (continuous_apply 0).prodMk (continuous_pi fun i =>
    (continuous_apply i.succ).sub (continuous_apply i.castSucc))

private theorem ae_original_vector_grid_zero :
    ∀ᵐ B : RadialWienerCoordinates ∂P, ∀ i, B i 0 = 0 := by
  let hW := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  apply ae_all_iff.mpr
  intro i
  have h := hW.eval_zero_ae_eq_zero
  change ∀ᵐ w : C(ℝ≥0,ℝ) ∂W, w 0 = 0 at h
  have hE : MeasurePreserving (Function.eval i : RadialWienerCoordinates → C(ℝ≥0,ℝ)) P W :=
    measurePreserving_eval (μ := fun _ : Fin 3 => W) i
  rw [← hE.map_eq] at h
  exact ae_of_ae_map hE.measurable.aemeasurable h

private theorem vectorGridValues_rotate {n : ℕ} (τ : Fin (n+1) → ℝ≥0)
    (e : R3 ≃ₗᵢ[ℝ] R3) (B : RadialWienerCoordinates) (i : Fin (n+1)) :
    vectorGridValues τ (rotateWienerCoordinatePaths e B) i = e (vectorGridValues τ B i) := by
  ext j
  rfl

private theorem vectorGridValues_step {n : ℕ} (τ : Fin (n+1) → ℝ≥0)
    (B : RadialWienerCoordinates) (i : Fin n) :
    vectorGridValues τ B i.succ - vectorGridValues τ B i.castSucc =
      originalWienerVectorGridStep τ B i := by
  ext j
  rfl

/-- Equality of every original, finite, ordered vector observation under
a fixed spatial rotation. The Gaussian hypothesis is the existing
single-time rotation calculation and may be discharged by exporting it. -/
theorem original_wienerVectorGrid_rotation_of_endpoints
    {n : ℕ} (τ : Fin (n+1) → ℝ≥0) (hτ : Monotone τ) (hτ0 : τ 0 = 0)
    (e : R3 ≃ₗᵢ[ℝ] R3)
    (hIso : ∀ d : ℝ≥0,
      ((Measure.pi (fun _ : Fin 3 => gaussianReal 0 d)).map
        (toLp 2 : (Fin 3 → ℝ) → R3)).map e =
        (Measure.pi (fun _ : Fin 3 => gaussianReal 0 d)).map
          (toLp 2 : (Fin 3 → ℝ) → R3)) :
    P.map (vectorGridValues τ ∘ rotateWienerCoordinatePaths e) =
      P.map (vectorGridValues τ) := by
  let X := vectorGridValues τ
  let Φ := @splitVectorGrid n
  let Z := originalWienerVectorGridStep τ
  let E (z : Fin n → R3) (i : Fin n) := e (z i)
  let J (z : Fin n → R3) : R3 × (Fin n → R3) := (0,z)
  have hX : Measurable X := measurable_vectorGridValues τ
  have hR : Measurable (rotateWienerCoordinatePaths (K := ℝ≥0) e) :=
    measurable_rotateWienerCoordinatePaths e
  have hZ : Measurable Z := measurable_pi_iff.mpr fun i => by
    change Measurable (fun B => originalWienerVectorGridStep τ B i)
    simp_rw [← vectorGridValues_step]
    exact ((measurable_pi_apply i.succ).comp hX).sub ((measurable_pi_apply i.castSucc).comp hX)
  have hE : Measurable E := measurable_pi_iff.mpr fun i =>
    e.continuous.measurable.comp (measurable_pi_apply i)
  have hJ : Measurable J := measurable_const.prodMk measurable_id
  have hΦ : MeasurableEmbedding Φ := continuous_splitVectorGrid.measurableEmbedding splitVectorGrid_injective
  have he : (P.map Z).map E = P.map Z := by
    have hLaw := originalWienerVectorGridStep_law τ hτ
    change P.map Z = _ at hLaw
    rw [hLaw]
    unfold E
    rw [Measure.pi_map_pi (f := fun _ : Fin n => (e : R3 → R3))
      (fun _ => e.continuous.measurable.aemeasurable)]
    simp_rw [hIso]
  have h0 : ∀ᵐ B ∂P, X B 0 = 0 := by
    filter_upwards [ae_original_vector_grid_zero] with B hB
    ext j
    change B j (τ 0) = 0
    rw [hτ0,hB j]
  have hBase : Φ ∘ X =ᵐ[P] J ∘ Z := by
    filter_upwards [h0] with B hB
    apply Prod.ext
    · exact hB
    · funext i
      exact vectorGridValues_step τ B i
  have hRot : Φ ∘ X ∘ rotateWienerCoordinatePaths e =ᵐ[P] J ∘ E ∘ Z := by
    filter_upwards [h0] with B hB
    apply Prod.ext
    · change vectorGridValues τ (rotateWienerCoordinatePaths e B) 0 = 0
      rw [vectorGridValues_rotate,show vectorGridValues τ B 0 = 0 from hB,e.map_zero]
    · funext i
      change vectorGridValues τ (rotateWienerCoordinatePaths e B) i.succ -
        vectorGridValues τ (rotateWienerCoordinatePaths e B) i.castSucc = e (Z B i)
      rw [vectorGridValues_rotate,vectorGridValues_rotate,← e.map_sub,vectorGridValues_step]
  apply hΦ.map_injective
  rw [Measure.map_map hΦ.measurable (hX.comp hR),Measure.map_map hΦ.measurable hX,
    Measure.map_congr hRot,Measure.map_congr hBase,
    ← Measure.map_map hJ (hE.comp hZ),← Measure.map_map hE hZ,he,
    Measure.map_map hJ hZ]

end WP.Probability.Wiener
