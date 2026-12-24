import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionRadialBridge
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeTangentSource

/-! Assemble the measured-tangent argument's finite snake source from the
original normalized excursion and its continuous conditional label kernel. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

/-- The unit-duration finite snake head law in the original lifetime and
label contour coordinates. -/
def normalizedFiniteSnakeLaw : ProbabilityMeasure (C(ℝ, ℝ) × C(ℝ, ℝ)) :=
  finiteSnakeLifetimeLabelLaw zero_le_one normalizedExcursionRadialBridgeLaw

/-- The lifetime marginal is the exact normalized excursion used when
constructing the conditional labels. -/
theorem normalizedFiniteSnakeLaw_fst :
    normalizedFiniteSnakeLaw.toMeasure.fst = normalizedExcursionRadialBridgeLaw.toMeasure :=
  Measure.fst_compProd _ _

/-- In the finite-side label coupling, the original scaled excursion source
supplies nonnegativity and Hölder regularity. Intersecting its conull
regularity set with the matched windows preserves the entire event mass. -/
theorem couple_finiteSnake_labels_of_scaled_excursion
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq Ω]
    {Λ a b : ℝ} (hΛ : 0 < Λ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Λ ^ 4)
    (P : Measure Ω) [IsProbabilityMeasure P] (e X : Ω → C(ℝ, ℝ))
    (heM : Measurable e) (hXM : Measurable X)
    (heLaw : P.map e = (scaledExcursionRadialBridgeLaw Λ).toMeasure)
    (η : Kernel Ω C(ℝ, ℝ)) [IsMarkovKernel η]
    (F : Set Ω) (hF : MeasurableSet F)
    (hLifetime : ∀ ω ∈ F, (∀ t, 0 ≤ X ω t) ∧ X ω 0 = 0 ∧
      (∀ t ∈ finiteEndWindows (Λ ^ 4) a b, e ω t = X ω (tangentTime (Λ ^ 4) a t)) ∧
      sInf (e ω '' Icc a b) = sInf (X ω '' (Iic (b - Λ ^ 4) ∪ Ici a)))
    (hPlane : ∀ ω ∈ F,
      IsGaussianProcess (fun (t : ℝ) (z : C(ℝ, ℝ)) ↦ z t) (η ω) ∧
      (∀ t : ℝ, (∫ z, z t ∂ η ω) = 0) ∧
      ∀ s t : ℝ, cov[fun z ↦ z s, fun z ↦ z t; η ω] = planeLifetimeCovariance (X ω) s t) :
    let κ := (finiteSnakeLabelKernelOnPaths (pow_nonneg hΛ.le 4)).comap e heM
    ∃ F' : Set Ω, F' ⊆ F ∧ MeasurableSet F' ∧ P F' = P F ∧
      ∃ Q : Measure ((Ω × C(ℝ, ℝ)) × (Ω × C(ℝ, ℝ))), IsProbabilityMeasure Q ∧
        Q.map (fun q => (e q.1.1, q.1.2)) = (P ⊗ₘ κ).map (fun q => (e q.1, q.2)) ∧
        Q.map (fun q => (X q.2.1, q.2.2)) = (P ⊗ₘ η).map (fun q => (X q.1, q.2)) ∧
        (∀ᵐ q ∂ Q, q.1.1 = q.2.1) ∧
        Q {q | q.1.1 = q.2.1 ∧ q.1.1 ∈ F' ∧
          ∀ t ∈ finiteEndWindows (Λ ^ 4) a b, q.1.2 t = q.2.2 (tangentTime (Λ ^ 4) a t)} = P F := by
  let G : Set C(ℝ, ℝ) := {w | (∀ t ∈ Icc 0 (Λ ^ 4), 0 ≤ w t) ∧
    ∃ K : ℝ≥0, HolderOnWith K (1 / 8) w (Icc 0 (Λ ^ 4))}
  let F' := F ∩ e ⁻¹' G
  have hG : MeasurableSet G := measurableSet_validFiniteSnakeLifetime (Λ ^ 4)
  have hF' : MeasurableSet F' := hF.inter (heM hG)
  have hAELaw : ∀ᵐ w ∂P.map e, w ∈ G := by
    rw [heLaw]
    exact ae_holder_scaledExcursionRadialBridgeLaw Λ hΛ
  have hAE : ∀ᵐ ω ∂P, e ω ∈ G := ae_of_ae_map heM.aemeasurable hAELaw
  have hPF : P F' = P F := by
    apply measure_congr
    filter_upwards [hAE] with ω hω
    simp only [F', mem_inter_iff, mem_preimage, hω, and_true]
  obtain ⟨Q, hQ, hFinite, hPlaneLaw, hSource, hGood⟩ :=
    couple_finiteSnake_labels_of_lifetime_event ha hab hb P e X heM hXM η F' hF'
      (fun ω hω => ⟨hω.2.1, hLifetime ω hω.1⟩) (fun _ hω => hω.2.2)
      (fun ω hω => hPlane ω hω.1)
  exact ⟨F', inter_subset_left, hF', hPF, Q, hQ, hFinite, hPlaneLaw, hSource, hGood.trans hPF⟩

end WP.V5.Brownian.TangentCoding
