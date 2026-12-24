import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalLabelCutoff.Depth
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.CommonRoute

/-! Literal finite decoration path length on the exact retained infinite
root/source marginal. Cemetery has only a scalar convention, no geometry. -/
noncomputable section
namespace WP.V5.Brownian.BC.PhysicalLabelCutoff
open MeasureTheory Common VertexRoot StarFactor RootPrefixGeometry DecorationPath Filter Set
open scoped _root_.Topology

abbrev RootSourcePair := CompleteWithCemetery × Spine (Real.pi/2)

def completeMarkedPatchPort (C : CompleteDecoration) : MarkedPatchPort :=
  ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩

lemma measurable_completeMarkedPatchPort : Measurable completeMarkedPatchPort := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  have hI : Measurable (Sigma.fst : (Σ I : BlackPort p,OtherChildren p I) → BlackPort p) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro I
    exact measurable_const
  exact (WP.V5.BC.measurable_sigma_inclusion p).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (hI.comp measurable_snd)))

def completeCutLength (C : CompleteDecoration) : ℝ :=
  cutLength ⟨C.1,(C.2.1.1,C.2.1.2,C.2.2.1)⟩

lemma measurable_completeCutLength : Measurable completeCutLength :=
  measurable_cutLength.comp measurable_completeMarkedPatchPort

def rootCutLength : CompleteWithCemetery → ℝ :=
  Sum.elim (fun _ => 0) completeCutLength

lemma measurable_rootCutLength : Measurable rootCutLength :=
  measurable_const.sumElim measurable_completeCutLength

lemma completeCutLength_nonneg (C : CompleteDecoration) : 0≤completeCutLength C :=
  cutLength_nonneg _

lemma rootCutLength_live (C : CompleteDecoration) : rootCutLength (Sum.inr C)=completeCutLength C := rfl

def rootSourceLaw (S : ClassicalSpineSource halfType) : Measure RootSourcePair :=
  (infiniteCompleteDecorationLaw.map Sum.inr).prod S.probability

lemma rootSourceLaw_probability (S : ClassicalSpineSource halfType) :
    IsProbabilityMeasure (rootSourceLaw S) := by
  let := NativeLawClosure.native_infiniteCompleteDecorationLaw_probability
  let : IsProbabilityMeasure (S.probability : Measure (Spine (Real.pi/2))) := S.isProbability
  have : IsProbabilityMeasure (infiniteCompleteDecorationLaw.map
      (Sum.inr : CompleteDecoration → CompleteWithCemetery)) := inferInstance
  change IsProbabilityMeasure ((infiniteCompleteDecorationLaw.map
    (Sum.inr : CompleteDecoration → CompleteWithCemetery)).prod
      (S.probability : Measure (Spine (Real.pi/2))))
  infer_instance

lemma rootSourceLaw_source (S : ClassicalSpineSource halfType) :
    (rootSourceLaw S).map Prod.snd=S.probability := by
  let := NativeLawClosure.native_infiniteCompleteDecorationLaw_probability
  let : IsProbabilityMeasure (S.probability : Measure (Spine (Real.pi/2))) := S.isProbability
  have : IsProbabilityMeasure (infiniteCompleteDecorationLaw.map
      (Sum.inr : CompleteDecoration → CompleteWithCemetery)) := inferInstance
  have he := (measurePreserving_snd (μ := infiniteCompleteDecorationLaw.map
    (Sum.inr : CompleteDecoration → CompleteWithCemetery))
    (ν := (S.probability : Measure (Spine (Real.pi/2))))).map_eq
  exact he

/-- The same exact finite chain used for the two projected physical paths.
The cemetery value is only a scalar convention. -/
def rootDecorationRouteLength : CompleteWithCemetery → ℝ :=
  Sum.elim (fun _ => 0) (fun C => decorationRouteLength (completeMarkedPatchPort C))

lemma measurable_rootDecorationRouteLength : Measurable rootDecorationRouteLength :=
  measurable_const.sumElim (measurable_decorationRouteLength.comp measurable_completeMarkedPatchPort)

/-- Tightness of the original common path length, on the literal retained
complete-root/source law. In particular no first moment is needed. -/
theorem actual_root_source_decoration_route_length_tight (S : ClassicalSpineSource halfType) :
    Tendsto (fun T : ℝ => rootSourceLaw S
      {q : RootSourcePair | T < rootDecorationRouteLength q.1}) atTop (𝓝 0) := by
  let E (T : ℝ) : Set RootSourcePair := {q | T < rootDecorationRouteLength q.1}
  have hMeas (T : ℝ) : MeasurableSet (E T) :=
    measurableSet_lt measurable_const (measurable_rootDecorationRouteLength.comp measurable_fst)
  have hAnti : Antitone E := fun _ _ h _ hq => lt_of_le_of_lt h hq
  have hEmpty : (⋂ T, E T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hlt := mem_iInter.mp hq (rootDecorationRouteLength q.1)
    exact lt_irrefl (rootDecorationRouteLength q.1) hlt
  let : IsProbabilityMeasure (rootSourceLaw S) := rootSourceLaw_probability S
  have hT := tendsto_measure_iInter_atTop (μ := rootSourceLaw S)
    (fun T => (hMeas T).nullMeasurableSet) hAnti ⟨0, measure_ne_top _ _⟩
  simpa only [Function.comp_def, E, hEmpty, measure_empty] using hT

/-- At every index the coupled route has the fixed complete-root marginal.
The next selected physical path length is therefore negligible at the exact
paper scale `(k+2)^(1/4)`, uniformly over these original code couplings. -/
theorem actual_code_joined_decoration_route_length_scaled (S : ClassicalSpineSource halfType)
    (Q : ℕ → Measure RootPrefixGluing.CodeJoined)
    (hMarg : ∀ k, (Q k).map Prod.snd = rootSourceLaw S) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun k : ℕ => Q k {p : RootPrefixGluing.CodeJoined |
      ε < rootDecorationRouteLength p.2.1 / Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))})
      atTop (𝓝 0) := by
  let a (k : ℕ) := Real.sqrt (Real.sqrt ((k+2 : ℕ) : ℝ))
  have ha : Tendsto a atTop atTop := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  have h := (actual_root_source_decoration_route_length_tight S).comp (ha.const_mul_atTop hε)
  apply h.congr'
  filter_upwards [] with k
  have haPos : 0 < a k := by
    exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))
  let E : Set RootSourcePair := {q | ε * a k < rootDecorationRouteLength q.1}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (measurable_rootDecorationRouteLength.comp measurable_fst)
  change rootSourceLaw S E = Q k {p | ε < rootDecorationRouteLength p.2.1 / a k}
  calc
    rootSourceLaw S E = ((Q k).map (Prod.snd : RootPrefixGluing.CodeJoined → RootSourcePair)) E :=
      congrArg (fun μ : Measure RootSourcePair => μ E) (hMarg k).symm
    _ = Q k (Prod.snd ⁻¹' E) := Measure.map_apply measurable_snd hE
    _ = _ := congrArg (fun A : Set RootPrefixGluing.CodeJoined => Q k A)
      (Set.ext (fun p => (lt_div_iff₀ haPos).symm))

end WP.V5.Brownian.BC.PhysicalLabelCutoff
