import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeJointProperties
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneSnakeTangentSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeUnitReadout

/-! Preserve the two lifetime–label marginals on the original latent
lifetime space while lifting the high matched-window event. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.TangentCoding

/-- The genuine finite and plane label kernels couple on the matched
lifetime event, retaining the two complete latent marginals. -/
theorem couple_transient_snake_labels_over_lifetime_event
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq Ω]
    {Λ a b : ℝ} (hΛ : 0 < Λ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Λ ^ 4)
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → C(ℝ, ℝ)) (X : Ω → PlaneSnakeTransientLifetime)
    (heM : Measurable e) (hXM : Measurable X)
    (heLaw : P.map e = (scaledExcursionRadialBridgeLaw Λ).toMeasure)
    (F : Set Ω) (hF : MeasurableSet F)
    (hLifetime : ∀ ω ∈ F,
      (∀ t ∈ finiteEndWindows (Λ ^ 4) a b, e ω t = (X ω).val.val (tangentTime (Λ ^ 4) a t)) ∧
      sInf (e ω '' Icc a b) = sInf ((X ω).val.val '' (Iic (b - Λ ^ 4) ∪ Ici a))) :
    let κ := (finiteSnakeLabelKernelOnPaths (pow_nonneg hΛ.le 4)).comap e heM
    let η := planeSnakeLabelKernel.comap (fun ω => (X ω).val) (measurable_subtype_coe.comp hXM)
    ∃ Q : Measure ((Ω × C(ℝ, ℝ)) × (Ω × C(ℝ, ℝ))), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = P ⊗ₘ κ ∧ Q.map Prod.snd = P ⊗ₘ η ∧
      Q {q | q.1.1 = q.2.1 ∧ q.1.1 ∈ F ∧
        ∀ t ∈ finiteEndWindows (Λ ^ 4) a b, q.1.2 t = q.2.2 (tangentTime (Λ ^ 4) a t)} = P F := by
  dsimp only
  let T := Λ ^ 4
  have hT : 0 ≤ T := pow_nonneg hΛ.le 4
  let G : Set C(ℝ, ℝ) := {w | (∀ t ∈ Icc 0 T, 0 ≤ w t) ∧ ∃ K : ℝ≥0, HolderOnWith K (1 / 8) w (Icc 0 T)}
  let F' := F ∩ e ⁻¹' G
  have hF' := hF.inter (heM (measurableSet_validFiniteSnakeLifetime T))
  have hRegular : ∀ᵐ ω ∂P, e ω ∈ G := by
    apply ae_of_ae_map heM.aemeasurable
    rw [heLaw]
    exact ae_holder_scaledExcursionRadialBridgeLaw Λ hΛ
  have hPF : P F' = P F := by
    apply measure_congr
    filter_upwards [hRegular] with ω hω
    simp only [F', mem_inter_iff, mem_preimage, hω, and_true]
  let κ := (finiteSnakeLabelKernelOnPaths hT).comap e heM
  let η := planeSnakeLabelKernel.comap (fun ω => (X ω).val) (measurable_subtype_coe.comp hXM)
  let _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ heM
  let _ : IsMarkovKernel η := Kernel.IsMarkovKernel.comap _ (measurable_subtype_coe.comp hXM)
  let _ : CompactSpace (finiteEndWindows T a b) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)
  let f := finiteLabelWindow T a b
  let g := planeLabelWindow (T := T) hab
  have hLabels (ω : Ω) (hw : ω ∈ F') : (κ ω).map f = (η ω).map g := by
    obtain ⟨hG, hMean, hCov⟩ := finiteSnakeLabelKernelOnPaths_moments hT (e ω) hw.2.1 hw.2.2
    obtain ⟨hG', hMean', hCov'⟩ := planeSnakeLabelKernel_moments (X ω).val
    obtain ⟨heq, hInf⟩ := hLifetime ω hw.1
    exact conditional_gaussian_window_law_match ha hab hb (e ω) (X ω).val.val hw.2.1
      (X ω).val.property.1 (X ω).val.property.2.1 heq hInf (κ ω) (η ω) hG hG' hMean hMean' hCov hCov'
  obtain ⟨Q, hQ, hQFin, hQPlane, hSame, hEvent⟩ := couple_label_kernels_over_source P κ η f g
    (measurable_finiteLabelWindow T a b) (measurable_planeLabelWindow hab) F' hF' hLabels
  let E (S : Set Ω) : Set ((Ω × C(ℝ, ℝ)) × (Ω × C(ℝ, ℝ))) :=
    {q | q.1.1 = q.2.1 ∧ q.1.1 ∈ S ∧
      ∀ t ∈ finiteEndWindows T a b, q.1.2 t = q.2.2 (tangentTime T a t)}
  have hEeq : E F' = {q | q.1.1 = q.2.1 ∧ q.1.1 ∈ F' ∧ f q.1.2 = g q.2.2} := by
    ext q
    simp only [E, mem_ofPred_eq]
    apply and_congr_right'
    apply and_congr_right'
    exact ⟨fun h => ContinuousMap.ext (fun t => h t t.property),
      fun h t ht => congrArg (fun p : C(finiteEndWindows T a b, ℝ) => p ⟨t, ht⟩) h⟩
  have hPreserved : E F' =ᵐ[Q] E F := by
    have hQRegular : ∀ᵐ q ∂Q, e q.1.1 ∈ G := by
      have hκ : ∀ᵐ p ∂P ⊗ₘ κ, e p.1 ∈ G :=
        (Measure.ae_compProd_iff ((heM.comp measurable_fst) (measurableSet_validFiniteSnakeLifetime T))).mpr
          (hRegular.mono fun _ h => ae_of_all _ fun _ => h)
      rw [← hQFin] at hκ
      exact ae_of_ae_map measurable_fst.aemeasurable hκ
    filter_upwards [hQRegular] with q hq
    simp only [E, F', mem_ofPred_eq, mem_inter_iff, mem_preimage, hq, and_true]
  have hE : Q (E F') = P F' := by rw [hEeq]; exact hEvent
  exact ⟨Q, hQ, hQFin, hQPlane, (measure_congr hPreserved).symm.trans (hE.trans hPF)⟩

end WP.V5.Brownian.TangentCoding
