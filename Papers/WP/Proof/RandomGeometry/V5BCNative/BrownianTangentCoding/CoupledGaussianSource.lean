import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ConditionalLabelWindow
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.JointLabelLifting

/-! Attach the two original conditional Gaussian label kernels over the
same lifetime coupling. The common good event retains the original sampled
lifetimes and every label in the two endpoint windows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace WP.V5.Brownian.TangentCoding

/-- On the CLG matched lifetime event, the Gaussian laws themselves yield a
measurable coupling of the full original labels with every endpoint label
matched. The two complete lifetime-label marginals retain their given kernels. -/
theorem couple_gaussian_labels_of_lifetime_event
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq Ω]
    {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (P : Measure Ω) [IsProbabilityMeasure P] (e X : Ω → C(ℝ,ℝ))
    (heM : Measurable e) (hXM : Measurable X)
    (κ η : Kernel Ω C(ℝ,ℝ)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (F : Set Ω) (hF : MeasurableSet F)
    (hLifetime : ∀ ω ∈ F, (∀ t ∈ Icc 0 T, 0 ≤ e ω t) ∧ (∀ t, 0 ≤ X ω t) ∧ X ω 0 = 0 ∧
      (∀ t ∈ finiteEndWindows T a b, e ω t = X ω (tangentTime T a t)) ∧
      sInf (e ω '' Icc a b) = sInf (X ω '' (Iic (b-T) ∪ Ici a)))
    (hFinite : ∀ ω ∈ F,
      IsGaussianProcess (fun (t : Icc 0 T) (z : C(ℝ,ℝ)) => z t) (κ ω) ∧
      (∀ t ∈ Icc 0 T, (∫ z, z t ∂ κ ω) = 0) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        cov[fun z => z s,fun z => z t; κ ω] = finiteLifetimeCovariance (e ω) s t)
    (hPlane : ∀ ω ∈ F, IsGaussianProcess (fun (t : ℝ) (z : C(ℝ,ℝ)) => z t) (η ω) ∧
      (∀ t : ℝ, (∫ z, z t ∂ η ω) = 0) ∧
      ∀ s t : ℝ, cov[fun z => z s,fun z => z t; η ω] = planeLifetimeCovariance (X ω) s t) :
    ∃ Q : Measure ((Ω × C(ℝ,ℝ)) × (Ω × C(ℝ,ℝ))), IsProbabilityMeasure Q ∧
      Q.map (fun q => (e q.1.1,q.1.2)) = (P ⊗ₘ κ).map (fun q => (e q.1,q.2)) ∧
      Q.map (fun q => (X q.2.1,q.2.2)) = (P ⊗ₘ η).map (fun q => (X q.1,q.2)) ∧
      (∀ᵐ q ∂ Q, q.1.1 = q.2.1) ∧
      Q {q | q.1.1 = q.2.1 ∧ q.1.1 ∈ F ∧
        ∀ t ∈ finiteEndWindows T a b, q.1.2 t = q.2.2 (tangentTime T a t)} = P F := by
  let _ : CompactSpace (finiteEndWindows T a b) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)
  let f := finiteLabelWindow T a b
  let g := planeLabelWindow (T := T) hab
  have hLaw (ω : Ω) (hω : ω ∈ F) : (κ ω).map f = (η ω).map g := by
    obtain ⟨he,hX,hX0,hPath,hMin⟩ := hLifetime ω hω
    obtain ⟨hG,hMean,hCov⟩ := hFinite ω hω
    obtain ⟨hG',hMean',hCov'⟩ := hPlane ω hω
    exact conditional_gaussian_window_law_match ha hab hb (e ω) (X ω) he hX hX0 hPath hMin
      (κ ω) (η ω) hG hG' hMean hMean' hCov hCov'
  obtain ⟨Q,hQ,h₁,h₂,hSame,hProb⟩ := couple_label_kernels_over_source P κ η f g
    (measurable_finiteLabelWindow T a b) (measurable_planeLabelWindow hab) F hF hLaw
  refine ⟨Q,hQ,?_,?_,hSame,?_⟩
  · have hMap : Measurable (fun q : Ω × C(ℝ,ℝ) => (e q.1,q.2)) :=
      (heM.comp measurable_fst).prodMk measurable_snd
    rw [← h₁,Measure.map_map hMap measurable_fst]
    rfl
  · have hMap : Measurable (fun q : Ω × C(ℝ,ℝ) => (X q.1,q.2)) :=
      (hXM.comp measurable_fst).prodMk measurable_snd
    rw [← h₂,Measure.map_map hMap measurable_snd]
    rfl
  · have hSets : {q : (Ω × C(ℝ,ℝ)) × (Ω × C(ℝ,ℝ)) | q.1.1 = q.2.1 ∧ q.1.1 ∈ F ∧
        (∀ t ∈ finiteEndWindows T a b, q.1.2 t = q.2.2 (tangentTime T a t))} =
      {q | q.1.1 = q.2.1 ∧ q.1.1 ∈ F ∧ f q.1.2 = g q.2.2} := by
      ext q
      simp only [mem_ofPred_eq]
      apply and_congr_right'
      apply and_congr_right'
      constructor
      · intro h
        apply ContinuousMap.ext
        exact fun t => h t t.property
      · intro h t ht
        exact congrArg (fun p : C(finiteEndWindows T a b,ℝ) => p ⟨t,ht⟩) h
    rw [hSets,hProb]

end WP.V5.Brownian.TangentCoding
