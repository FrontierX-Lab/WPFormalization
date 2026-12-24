import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.Carrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.WholePrefixCoupling.Lift
import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixCoupling.Existence

/-! Actual finite whole marked-tree / whole strict-source coupling. Public
statements use only the original raw laws and separate probability facts;
no proof-dependent probability-wrapper DATA enters their types. -/
noncomputable section
namespace WP.V5.Brownian.BC.WholePrefixCoupling
open Common Common.Followup NativePrefixCoupling MeasurePrefixTV
open MeasureTheory ProbabilityTheory Set

/-- The original complete-side-tree source prefix, including the live tag. -/
def sourcePrefix (θ : SpineType) (h : ℕ) (w : Spine θ.val) : FullPrefixCarrier h :=
  Sum.inr (takePrefix h w.val)

def wholeMismatch (θ : SpineType) (h : ℕ) : Set (MarkedFiniteTree × Spine θ.val) :=
  {q | actualPrefixCode h q.1≠sourcePrefix θ h q.2}

lemma measurable_sourcePrefix (θ : SpineType) (h : ℕ) : Measurable (sourcePrefix θ h) :=
  measurable_inr.comp (measurable_spinePrefix θ h)

lemma measurableSet_wholeMismatch (θ : SpineType) (h : ℕ) : MeasurableSet (wholeMismatch θ h) :=
  (measurableSet_eq_fun ((measurable_actualPrefixCode h).comp measurable_fst)
    ((measurable_sourcePrefix θ h).comp measurable_snd)).compl

/-- The SAME original whole marked tree and SAME Source, every h including0
and every positive native N. Full prefix mismatch is exactly the original
supremum-of-events TV, with no factor two or resampled side-tree replacement. -/
theorem actual_whole_prefix_coupling_with_source (θ : SpineType) (S : ClassicalSpineSource θ)
    (N h : ℕ) (hN : 0<N) :
    ∃ Q : Measure (MarkedFiniteTree × Spine θ.val),IsProbabilityMeasure Q ∧
      Q.map Prod.fst=fixedSizeMarkedTreeMeasure θ.val N ∧ Q.map Prod.snd=S.probability ∧
      Q.real (wholeMismatch θ h)=prefixEventTV θ N h := by
  let : IsProbabilityMeasure (fixedSizeMarkedTreeMeasure θ.val N) := fixedSizeMarked_probability θ N hN
  let : IsProbabilityMeasure S.probability := S.isProbability
  let : Nonempty MarkedFiniteTree := nonempty_of_isProbabilityMeasure (fixedSizeMarkedTreeMeasure θ.val N)
  let : Nonempty (Spine θ.val) := nonempty_of_isProbabilityMeasure S.probability
  obtain ⟨R,hR,hfst,hsnd,herr⟩ := actual_prefix_coupling_with_source θ S N h hN
  let : IsProbabilityMeasure R := hR
  obtain ⟨Q,hQ,hQfst,hQsnd,hpair⟩ := exists_whole_lift
    (fixedSizeMarkedTreeMeasure θ.val N) S.probability (actualPrefixCode h)
    (measurable_actualPrefixCode h) (sourcePrefix θ h) (measurable_sourcePrefix θ h) R hfst hsnd
  have hp : Measurable (fun q : MarkedFiniteTree × Spine θ.val =>
      (actualPrefixCode h q.1,sourcePrefix θ h q.2)) :=
    ((measurable_actualPrefixCode h).comp measurable_fst).prodMk
      ((measurable_sourcePrefix θ h).comp measurable_snd)
  have hE : MeasurableSet {p : FullPrefixCarrier h × FullPrefixCarrier h | p.1≠p.2} :=
    (measurableSet_fullPrefix_equal h).compl
  have he : Q (wholeMismatch θ h)=R {p | p.1≠p.2} := by
    calc
      _=(Q.map (fun q => (actualPrefixCode h q.1,sourcePrefix θ h q.2))) {p | p.1≠p.2} :=
        (Measure.map_apply hp hE).symm
      _=_ := congrArg (fun μ => μ {p | p.1≠p.2}) hpair
  exact ⟨Q,hQ,hQfst,hQsnd,(congrArg ENNReal.toReal he).trans herr⟩

/-- Existence is the genuine native Ionescu--Tulcea Source, not an assumed
ordinary-source existence leaf or a field asserting a coupling result. -/
theorem actual_whole_source_prefix_coupling (θ : SpineType) (N h : ℕ) (hN : 0<N) :
    ∃ S : ClassicalSpineSource θ,
    ∃ Q : Measure (MarkedFiniteTree × Spine θ.val),IsProbabilityMeasure Q ∧
      Q.map Prod.fst=fixedSizeMarkedTreeMeasure θ.val N ∧ Q.map Prod.snd=S.probability ∧
      Q.real (wholeMismatch θ h)=prefixEventTV θ N h := by
  obtain ⟨S⟩ := classical_spine_source_exists θ
  exact ⟨S,actual_whole_prefix_coupling_with_source θ S N h hN⟩

end WP.V5.Brownian.BC.WholePrefixCoupling
