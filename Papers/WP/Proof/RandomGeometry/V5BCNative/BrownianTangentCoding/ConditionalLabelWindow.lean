import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.GaussianWindowLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.WindowLifetimeMatch
import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.Lift

/-! On a matching pair of lifetime paths, the actual centred conditional
Gaussian labels have the same whole window law, by their computed covariance.
The shared labels can be lifted to the two full conditional path laws. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Set MeasureTheory ProbabilityTheory

namespace WP.V5.Brownian.TangentCoding

private theorem continuous_tangentTime_endWindows {T a b : ℝ} (hab : a < b) :
    Continuous (fun t : finiteEndWindows T a b => tangentTime T a t) := by
  change Continuous ((finiteEndWindows T a b).domRestrict (tangentTime T a))
  apply continuousOn_iff_continuous_domRestrict.mp
  exact ((continuous_id.continuousOn (s := Icc 0 a)).congr
    (fun _ ht => tangentTime_of_first (T := T) ht)).union_of_isClosed
    (((continuous_id.sub continuous_const).continuousOn (s := Icc b T)).congr
      (fun _ ht => tangentTime_of_last hab ht)) isClosed_Icc isClosed_Icc

def finiteLabelWindow (T a b : ℝ) (z : C(ℝ,ℝ)) : C(finiteEndWindows T a b,ℝ) :=
  ⟨fun t => z t, z.continuous.comp continuous_subtype_val⟩

def planeLabelWindow {T a b : ℝ} (hab : a < b) (Z : C(ℝ,ℝ)) : C(finiteEndWindows T a b,ℝ) :=
  ⟨fun t => Z (tangentTime T a t), Z.continuous.comp (continuous_tangentTime_endWindows hab)⟩

private theorem endWindows_compactSpace (T a b : ℝ) : CompactSpace (finiteEndWindows T a b) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)

theorem measurable_finiteLabelWindow (T a b : ℝ) : Measurable (finiteLabelWindow T a b) := by
  let _ : CompactSpace (finiteEndWindows T a b) := endWindows_compactSpace T a b
  exact ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval t.val

theorem measurable_planeLabelWindow {T a b : ℝ} (hab : a < b) :
    Measurable (planeLabelWindow (T := T) hab) := by
  let _ : CompactSpace (finiteEndWindows T a b) := endWindows_compactSpace T a b
  exact ContinuousMap.measurable_iff_eval.mpr fun t => ContinuousMap.measurable_eval (tangentTime T a t)

/-- Given the two original lifetime paths, the actual conditional label
windows have the same distribution when the lifetime matching event holds. -/
theorem conditional_gaussian_window_law_match {T a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    (e X : ℝ → ℝ) (he : ∀ u ∈ Icc 0 T, 0 ≤ e u) (hX : ∀ u, 0 ≤ X u) (hX0 : X 0 = 0)
    (hPath : ∀ u ∈ finiteEndWindows T a b, e u = X (tangentTime T a u))
    (hMin : sInf (e '' Icc a b) = sInf (X '' (Iic (b-T) ∪ Ici a)))
    (μ ν : Measure C(ℝ,ℝ))
    (hFinite : IsGaussianProcess (fun (t : Icc 0 T) (z : C(ℝ,ℝ)) => z t) μ)
    (hPlane : IsGaussianProcess (fun (t : ℝ) (z : C(ℝ,ℝ)) => z t) ν)
    (hFiniteMean : ∀ t ∈ Icc 0 T, (∫ z, z t ∂μ) = 0)
    (hPlaneMean : ∀ t : ℝ, (∫ z, z t ∂ν) = 0)
    (hFiniteCov : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      cov[fun z => z s,fun z => z t; μ] = finiteLifetimeCovariance e s t)
    (hPlaneCov : ∀ s t : ℝ, cov[fun z => z s,fun z => z t; ν] = planeLifetimeCovariance X s t) :
    μ.map (finiteLabelWindow T a b) = ν.map (planeLabelWindow (T := T) hab) := by
  let _ : CompactSpace (finiteEndWindows T a b) := endWindows_compactSpace T a b
  let mkTime (t : finiteEndWindows T a b) : Icc 0 T :=
    ⟨t.val,finiteEndWindows_subset_duration ha hab hb t.property⟩
  apply gaussian_continuous_readout_law_eq μ ν (finiteLabelWindow T a b) (planeLabelWindow hab)
    (measurable_finiteLabelWindow T a b) (measurable_planeLabelWindow hab)
    (hFinite.comp_right mkTime) (hPlane.comp_right (fun t : finiteEndWindows T a b => tangentTime T a t))
  · intro t
    exact (hFiniteMean t (mkTime t).property).trans (hPlaneMean (tangentTime T a t)).symm
  · intro s t
    exact (hFiniteCov s (mkTime s).property t (mkTime t).property).trans
      ((endpoint_lifetimeCovariance_match ha hab hb e X he hX hX0 hPath hMin s.property t.property).trans
        (hPlaneCov (tangentTime T a s) (tangentTime T a t)).symm)

/-- The exact equality of whole Gaussian window laws gives a coupling of
the two full label paths with identical labels at every common window time. -/
theorem full_conditional_labels_coupled_on_window {T a b : ℝ} (hab : a < b)
    (μ ν : Measure C(ℝ,ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ.map (finiteLabelWindow T a b) = ν.map (planeLabelWindow (T := T) hab)) :
    ∃ ρ : Measure (C(ℝ,ℝ) × C(ℝ,ℝ)), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = ν ∧
      ∀ᵐ w ∂ ρ, ∀ t ∈ finiteEndWindows T a b, w.1 t = w.2 (tangentTime T a t) := by
  let K := finiteEndWindows T a b
  let _ : CompactSpace K := endWindows_compactSpace T a b
  let f := finiteLabelWindow T a b
  let g := planeLabelWindow (T := T) hab
  have hf : Measurable f := measurable_finiteLabelWindow T a b
  have hg : Measurable g := measurable_planeLabelWindow hab
  let D (v : C(K,ℝ)) := (v,v)
  have hD : Measurable D := measurable_id.prodMk measurable_id
  let R := (μ.map f).map D
  let _ : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have h₁ : R.map Prod.fst = μ.map f := by
    rw [Measure.map_map measurable_fst hD]
    exact Measure.map_id
  have h₂ : R.map Prod.snd = ν.map g := by
    rw [Measure.map_map measurable_snd hD]
    exact Measure.map_id.trans h
  obtain ⟨Q,hQ,hF,hG,hPair⟩ := BC.WholePrefixCoupling.exists_whole_lift μ ν f hf g hg R h₁ h₂
  refine ⟨Q,hQ,hF,hG,?_⟩
  have hDiag : MeasurableSet {q : C(K,ℝ) × C(K,ℝ) | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hGood : ∀ᵐ q ∂ R, q.1 = q.2 :=
    (ae_map_iff hD.aemeasurable hDiag).mpr (Filter.Eventually.of_forall fun _ => rfl)
  have hAe := ae_of_ae_map ((hf.comp measurable_fst).prodMk (hg.comp measurable_snd)).aemeasurable
    (show ∀ᵐ q ∂ Q.map (fun w => (f w.1,g w.2)), q.1 = q.2 by rw [hPair]; exact hGood)
  filter_upwards [hAe] with w hw t ht
  exact congrArg (fun r : C(K,ℝ) => r ⟨t,ht⟩) hw

end WP.V5.Brownian.TangentCoding
