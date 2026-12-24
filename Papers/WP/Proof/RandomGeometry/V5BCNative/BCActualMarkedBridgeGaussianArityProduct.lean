import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeWienerIncrements
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianOrthogonalReadout

/-! The original joint Gaussian block vector projects to the exact scalar arity product. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Endpoint := EuclideanSpace ℝ (Fin 2)
private abbrev Blocks (r : ℕ) := PiLp 2 (fun _ : Fin r => Endpoint)

private theorem measurable_arity_projection : Measurable (fun x : Endpoint => x 0) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable

private theorem measurable_arity_vector {r : ℕ} :
    Measurable (fun X : Blocks r => fun j => X j 0) :=
  measurable_pi_iff.mpr fun j =>
    measurable_arity_projection.comp
      (PiLp.continuous_apply 2 (fun _ : Fin r => Endpoint) j).measurable

/-- First-coordinate projection of the actual independent Gaussian blocks. -/
theorem actualMarkedBridgeMultiblockGaussianLaw_map_arity (r : ℕ) :
    (actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r)).map (fun X j => X j 0) =
      Measure.pi (fun _ : Fin r => actualMarkedBridgeArityGaussian) := by
  let μ : Measure Endpoint := actualMarkedBridgeGaussianLaw
  let : IsProbabilityMeasure μ := actualMarkedBridgeGaussianLaw.prop
  have hPack : Measurable (@WithLp.toLp 2 (∀ _ : Fin r, Endpoint)) :=
    (MeasurableEquiv.toLp 2 _).measurable
  change ((Measure.pi fun _ : Fin r => μ).map (WithLp.toLp 2)).map (fun X j => X j 0) = _
  rw [Measure.map_map measurable_arity_vector hPack]
  change (Measure.pi fun _ : Fin r => μ).map (fun x j => x j 0) = _
  rw [Measure.pi_map_pi (fun _ => measurable_arity_projection.aemeasurable)]
  simp only [μ, actualMarkedBridgeGaussian_map_arity]

/-- Read the actual prefix arity coordinates followed by the independent terminal arity. -/
def actualMarkedBridgeAllGaussianArities {r : ℕ} (X : Blocks r × Endpoint) :
    Fin (r + 1) → ℝ :=
  Fin.snoc (fun j => X.1 j 0) (X.2 0)

/-- The complete unconditioned Gaussian arity vector has exactly the scalar product law. -/
theorem actualMarkedBridgeAllGaussianArities_map (r : ℕ) :
    ((actualMarkedBridgeMultiblockGaussianLaw r : Measure (Blocks r)).prod
      (actualMarkedBridgeGaussianLaw : Measure Endpoint)).map actualMarkedBridgeAllGaussianArities =
      Measure.pi (fun _ : Fin (r + 1) => actualMarkedBridgeArityGaussian) := by
  let μ : Measure (Blocks r) := actualMarkedBridgeMultiblockGaussianLaw r
  let ν : Measure Endpoint := actualMarkedBridgeGaussianLaw
  let η := actualMarkedBridgeArityGaussian
  let : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 _))
  let π (j : Fin (r + 1)) : Type := ℝ
  let e := MeasurableEquiv.piFinSuccAbove π (Fin.last r)
  let P (X : Blocks r × Endpoint) : ℝ × (Fin r → ℝ) :=
    (X.2 0, fun j => X.1 j 0)
  have hP : Measurable P :=
    (measurable_arity_projection.comp measurable_snd).prodMk
      (measurable_arity_vector.comp measurable_fst)
  have hSnoc : actualMarkedBridgeAllGaussianArities (r := r) = e.symm ∘ P := by
    funext X
    change Fin.snoc (fun j => X.1 j 0) (X.2 0) =
      @Fin.insertNth r (fun _ => ℝ) (Fin.last r) (X.2 0) (fun j => X.1 j 0)
    rw [Fin.insertNth_last]
    rfl
  have hProd : (μ.prod ν).map P = η.prod (Measure.pi fun _ : Fin r => η) := by
    have hLeft : Measurable (fun X : Blocks r × Endpoint => Prod.swap X) := measurable_swap
    let f (X : Endpoint × Blocks r) := Prod.map (fun x : Endpoint => x 0)
      (fun X j => X j 0) X
    have hF : Measurable f := measurable_arity_projection.prodMap measurable_arity_vector
    change (μ.prod ν).map (f ∘ Prod.swap) = _
    rw [← Measure.map_map hF hLeft, Measure.prod_swap, ← Measure.map_prod_map _ _
      measurable_arity_projection measurable_arity_vector]
    change (ν.map (fun X => X 0)).prod (μ.map (fun X j => X j 0)) = _
    rw [actualMarkedBridgeGaussian_map_arity, actualMarkedBridgeMultiblockGaussianLaw_map_arity]
  change (μ.prod ν).map actualMarkedBridgeAllGaussianArities = _
  rw [hSnoc, ← Measure.map_map e.symm.measurable hP, hProd]
  exact ((measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => η)
    (Fin.last r)).symm e).map_eq

end WP.V5.Brownian.BC.OrdinaryOffspring
