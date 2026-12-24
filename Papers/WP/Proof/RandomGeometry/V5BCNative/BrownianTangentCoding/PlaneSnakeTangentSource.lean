import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeLabelKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.NormalizedFiniteSnake

/-! The two original conditional label kernels give the matched labels
on a single coupled lifetime event. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory

namespace WP.V5.Brownian.TangentCoding

/-- Given the original joint lifetime event, its Gaussian label lift
preserves the full event probability. Both label measures are supplied
by the original finite and plane kernels on the same two lifetimes. -/
theorem couple_finite_and_plane_labels_of_scaled_excursion
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq Ω]
    {Λ a b : ℝ} (hΛ : 0 < Λ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Λ ^ 4)
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → C(ℝ, ℝ)) (X : Ω → PlaneSnakeHolderLifetime)
    (heM : Measurable e) (hXM : Measurable X)
    (heLaw : P.map e = (scaledExcursionRadialBridgeLaw Λ).toMeasure)
    (F : Set Ω) (hF : MeasurableSet F)
    (hLifetime : ∀ ω ∈ F,
      (∀ t ∈ finiteEndWindows (Λ ^ 4) a b, e ω t = (X ω).val (tangentTime (Λ ^ 4) a t)) ∧
      sInf (e ω '' Icc a b) = sInf ((X ω).val '' (Iic (b - Λ ^ 4) ∪ Ici a))) :
    let κ := (finiteSnakeLabelKernelOnPaths (pow_nonneg hΛ.le 4)).comap e heM
    let η := planeSnakeLabelKernel.comap X hXM
    ∃ F' : Set Ω, F' ⊆ F ∧ MeasurableSet F' ∧ P F' = P F ∧
      ∃ Q : Measure ((Ω × C(ℝ, ℝ)) × (Ω × C(ℝ, ℝ))), IsProbabilityMeasure Q ∧
        Q.map (fun q => (e q.1.1, q.1.2)) = (P ⊗ₘ κ).map (fun q => (e q.1, q.2)) ∧
        Q.map (fun q => ((X q.2.1).val, q.2.2)) = (P ⊗ₘ η).map (fun q => ((X q.1).val, q.2)) ∧
        (∀ᵐ q ∂ Q, q.1.1 = q.2.1) ∧
        Q {q | q.1.1 = q.2.1 ∧ q.1.1 ∈ F' ∧
          ∀ t ∈ finiteEndWindows (Λ ^ 4) a b, q.1.2 t = q.2.2 (tangentTime (Λ ^ 4) a t)} = P F := by
  dsimp only
  let η := planeSnakeLabelKernel.comap X hXM
  let _ : IsMarkovKernel η := Kernel.IsMarkovKernel.comap _ hXM
  refine couple_finiteSnake_labels_of_scaled_excursion hΛ ha hab hb P e (fun ω => (X ω).val)
    heM (measurable_subtype_coe.comp hXM) heLaw η F hF ?_ ?_
  · intro ω hω
    exact ⟨(X ω).property.1, (X ω).property.2.1, hLifetime ω hω⟩
  · intro ω _
    rw [show η ω = planeSnakeLabelKernel (X ω) from Kernel.comap_apply _ _ _]
    exact planeSnakeLabelKernel_moments (X ω)

end WP.V5.Brownian.TangentCoding
