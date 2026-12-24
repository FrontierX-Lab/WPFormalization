import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLabelErrorBorel
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The actual signed edge labels live in the uniform metric.
A single separable closed subspace contains every original finite
step path and every continuous limit path. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC.RawOrdinaryContour

open Common WPQStarClassCoupling CodeCoordinates WP.V5.Brownian.BC.Geometry
open BoundedContinuousFunction

/-- A discrete copy of contour time is used only for bounded function
regularity. The uniform norm and the original time values stay the same. -/
structure RawTime where
  val : I

instance rawTimeTopology : TopologicalSpace RawTime := ⊥
instance rawTimeDiscrete : DiscreteTopology RawTime := ⟨rfl⟩

abbrev BoundedLabel := RawTime →ᵇ ℝ

private def scaledOppositeTime (L : ℕ) (s : I) : ℝ := (L:ℝ)*(unitInterval.symm s:ℝ)

private def ceilIndex (L : ℕ) (s : I) : Fin (L+1) :=
  ⟨⌈scaledOppositeTime L s⌉₊,by
    apply Nat.lt_succ_of_le
    apply Nat.ceil_le.mpr
    exact mul_le_of_le_one_right (Nat.cast_nonneg L) (unitInterval.symm s).property.2⟩

/-- Step cells together with their separate integer turning points. -/
abbrev ContourCell (L : ℕ) := Fin (L+1) ⊕ Fin (L+1)

private def stepCell (L : ℕ) (s : RawTime) : ContourCell L :=
  let j := ceilIndex L s.val
  if (j.val:ℝ) = scaledOppositeTime L s.val then Sum.inr j
  else Sum.inl ⟨j.val-1,(Nat.sub_le _ _).trans_lt j.isLt⟩

def boundedSteps (L : ℕ) (value : ContourCell L → ℝ) : BoundedLabel :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s => value (stepCell L s))
    continuous_of_discreteTopology ‖value‖ (fun s => by
      have h := (dist_pi_le_iff (dist_nonneg : 0 ≤ dist value 0)).mp le_rfl (stepCell L s)
      simpa only [Pi.zero_apply,dist_zero_right] using h)

def boundedContinuousPath (c : C(I,ℝ)) : BoundedLabel :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s => c s.val)
    continuous_of_discreteTopology ‖c‖ (fun s => ContinuousMap.norm_coe_le_norm c s.val)

theorem continuous_boundedSteps (L : ℕ) : Continuous (boundedSteps L) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul]
  apply (BoundedContinuousFunction.dist_le (dist_nonneg : 0 ≤ dist f g)).mpr
  intro s
  exact (dist_pi_le_iff (dist_nonneg : 0 ≤ dist f g)).mp le_rfl (stepCell L s)

theorem continuous_boundedContinuousPath : Continuous boundedContinuousPath := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul]
  exact (BoundedContinuousFunction.dist_le (dist_nonneg : 0 ≤ dist f g)).mpr
    (fun s => ContinuousMap.dist_apply_le_dist (f:=f) (g:=g) s.val)

private def labelSupport : Set BoundedLabel :=
  closure (range boundedContinuousPath ∪ ⋃ L : ℕ, range (boundedSteps L))

/-- Common complete separable carrier for the original raw step
labels and their continuous limit paths, with the literal sup metric. -/
def LabelSpace := ↥labelSupport

instance labelSpaceMetric : MetricSpace LabelSpace := inferInstanceAs (MetricSpace ↥labelSupport)
instance labelSpaceComplete : CompleteSpace LabelSpace := isClosed_closure.completeSpace_coe

private theorem range_isSeparable_of_continuous {A B : Type*}
    [TopologicalSpace A] [SeparableSpace A] [Nonempty A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) : IsSeparable (range f) := by
  have h : IsSeparable (univ : Set A) :=
    ⟨range (denseSeq A),countable_range _,(denseRange_denseSeq A).closure_range.ge⟩
  rw [←image_univ]
  exact h.image hf

instance labelSpaceSeparable : SeparableSpace LabelSpace := by
  have hA := range_isSeparable_of_continuous continuous_boundedContinuousPath
  have hB : IsSeparable (⋃ L : ℕ, range (boundedSteps L)) :=
    IsSeparable.iUnion (fun L => range_isSeparable_of_continuous (continuous_boundedSteps L))
  exact ((hA.union hB).closure).separableSpace

instance labelSpaceMeasurableSpace : MeasurableSpace LabelSpace := borel LabelSpace
instance labelSpaceBorel : BorelSpace LabelSpace := ⟨rfl⟩

def LabelSpace.eval (c : LabelSpace) (s : I) : ℝ := c.val ⟨s⟩

theorem label_dist_le_iff (x y : LabelSpace) (r : ℝ) (hr : 0 ≤ r) :
    dist x y ≤ r ↔ ∀ s : I, |x.eval s-y.eval s| ≤ r := by
  change dist x.val y.val ≤ r ↔ _
  rw [BoundedContinuousFunction.dist_le hr]
  constructor
  · intro h s
    exact h ⟨s⟩
  · rintro h ⟨s⟩
    exact h s

def ofSteps (L : ℕ) (edge : ContourCell L → ℝ) : LabelSpace :=
  ⟨boundedSteps L edge,subset_closure (Or.inr (mem_iUnion.mpr ⟨L,mem_range_self edge⟩))⟩

def ofContinuous (c : C(I,ℝ)) : LabelSpace :=
  ⟨boundedContinuousPath c,subset_closure (Or.inl (mem_range_self c))⟩

theorem continuous_ofSteps (L : ℕ) : Continuous (ofSteps L) :=
  (continuous_boundedSteps L).subtype_mk _

theorem continuous_ofContinuous : Continuous ofContinuous :=
  continuous_boundedContinuousPath.subtype_mk _

@[simp] theorem ofContinuous_eval (c : C(I,ℝ)) (s : I) : (ofContinuous c).eval s = c s := rfl

private def visitLength (t : StrictFiniteTree 0) : ℕ := (finiteContourOppositeVisits t.val).length

private theorem measurable_visitLength : Measurable visitLength := by
  have h : Measurable (fun t : FiniteTree => (finiteContourOppositeVisits t).length) := by
    simp only [finiteContourOppositeVisits_length,finiteContourEdgeVisits_length]
    apply WP.V5.BC.measurable_sigma_sections
    intro s
    exact (measurable_const : Measurable (fun _ : Coordinates s => 4*s.numLeaves-2))
  exact h.comp measurable_subtype_coe

/-- BC permits a fixed adjacent edge for each vertex. Use the parent
edge, and use the normalized incident root edge at the old root. -/
def fixedVertexContourLabel (t : StrictFiniteTree 0) (k : ℕ) : ℝ :=
  let a := (contourVisitStartTag (decode t.val.1 t.val.2) (finiteOppositeVisitAt t.val k)).map Prod.fst
  ((a.bind (trace (.inl t.val))).map Prod.snd).getD 0

theorem measurable_fixedVertexContourLabel (k : ℕ) :
    Measurable (fun t : StrictFiniteTree 0 => fixedVertexContourLabel t k) := by
  let f (x : FiniteTree×Option (List Bool)) :=
    ((x.2.bind (trace (.inl x.1))).map Prod.snd).getD 0
  have hf : Measurable f := by
    apply measurable_prod_option f measurable_const
    apply measurable_from_prod_countable_left
    intro p
    exact (measurable_trace_label p).comp measurable_inl
  let tag (t : FiniteTree) := contourVisitStartTag (decode t.1 t.2) (finiteOppositeVisitAt t k)
  have htag : Measurable tag := measurable_finiteOppositeVisitStartTag k
  let read (a : ContourCornerTag) := a.map Prod.fst
  have hread : Measurable read := measurable_option_map measurable_fst
  exact (hf.comp (measurable_id.prodMk (hread.comp htag))).comp measurable_subtype_coe

/-- The fixed choice is indeed the parent label of the exact indexed
vertex. In particular repeated visits cannot change it. -/
theorem fixedVertexContourLabel_eq_incoming (t : StrictFiniteTree 0) (k : ℕ) :
    fixedVertexContourLabel t k =
      incomingLabel (.inl t.val) (finiteOriginIndexedSpineVertex t k) := by
  classical
  let a := (contourVisitStartTag (decode t.val.1 t.val.2) (finiteOppositeVisitAt t.val k)).map Prod.fst
  let Valid : Prop := match a with
    | none => True
    | some p => ValidAddress (.inl t.val) p
  change ((a.bind (trace (.inl t.val))).map Prod.snd).getD 0 =
    incomingLabel (.inl t.val) (if h : Valid then ⟨a,h⟩ else rootVertex (.inl t.val))
  by_cases h : Valid
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h]
    cases ha : a with
    | none => rfl
    | some p =>
      cases hp : trace (.inl t.val) p with
      | none =>
        simp [incomingLabel,rootVertex,hp]
      | some pair =>
        exfalso
        exact h (by simp [Valid,ha,ValidAddress,hp])

private def fixedCellValue (n : ℕ) (t : StrictFiniteTree 0) {L : ℕ} (i : ContourCell L) : ℝ :=
  ((n:ℝ)+1)^(-(1/4:ℝ)) *
    match i with
    | Sum.inl e => actualOppositeContourEdgeLabel t e.val
    | Sum.inr v => fixedVertexContourLabel t v.val

/-- The literal signed contour process at its original BC scale,
using a single adjacent edge at every repeated vertex. -/
def actualScaledLabels (n : ℕ) (t : StrictFiniteTree 0) : LabelSpace :=
  ofSteps (visitLength t) (fixedCellValue n t)

theorem actualScaledLabels_eval_open (n : ℕ) (t : StrictFiniteTree 0) (s : I)
    (h : let x := ((finiteContourOppositeVisits t.val).length:ℝ)*(unitInterval.symm s:ℝ)
      ((⌈x⌉₊:ℕ):ℝ) ≠ x) :
    (actualScaledLabels n t).eval s =
      ((n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue t s := by
  change fixedCellValue n t (stepCell (visitLength t) ⟨s⟩) = _
  have h' : ((ceilIndex (visitLength t) s).val:ℝ) ≠ scaledOppositeTime (visitLength t) s := h
  simp only [stepCell,ite_eq_right h']
  rfl

theorem actualScaledLabels_eval_turn (n : ℕ) (t : StrictFiniteTree 0) (s : I)
    (h : let x := ((finiteContourOppositeVisits t.val).length:ℝ)*(unitInterval.symm s:ℝ)
      ((⌈x⌉₊:ℕ):ℝ) = x) :
    (actualScaledLabels n t).eval s =
      ((n:ℝ)+1)^(-(1/4:ℝ))*incomingLabel (.inl t.val) (finiteOriginIndexedSpineVertex t
        ⌈((finiteContourOppositeVisits t.val).length:ℝ)*(unitInterval.symm s:ℝ)⌉₊) := by
  change fixedCellValue n t (stepCell (visitLength t) ⟨s⟩) = _
  have h' : ((ceilIndex (visitLength t) s).val:ℝ) = scaledOppositeTime (visitLength t) s := h
  simp only [stepCell,ite_eq_left h']
  exact congrArg (fun x => ((n:ℝ)+1)^(-(1/4:ℝ))*x) (fixedVertexContourLabel_eq_incoming t _)

theorem measurable_actualScaledLabels (n : ℕ) : Measurable (actualScaledLabels n) := by
  intro U hU
  let f (L : ℕ) (t : StrictFiniteTree 0) := ofSteps L (fixedCellValue n t)
  have hf (L : ℕ) : Measurable (f L) := by
    apply (continuous_ofSteps L).measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | inl e => exact (measurable_actualOppositeContourEdgeLabel e.val).const_mul _
    | inr v => exact (measurable_fixedVertexContourLabel v.val).const_mul _
  have hPre : actualScaledLabels n ⁻¹' U =
      ⋃ L : ℕ, f L ⁻¹' U ∩ visitLength ⁻¹' {L} := by
    ext t
    constructor
    · intro ht
      exact mem_iUnion.mpr ⟨visitLength t,ht,rfl⟩
    · intro ht
      obtain ⟨L,hU,hL⟩ := mem_iUnion.mp ht
      have he : visitLength t = L := hL
      change f (visitLength t) t ∈ U
      rwa [he]
  rw [hPre]
  exact MeasurableSet.iUnion (fun L => (hf L hU).inter (measurable_visitLength (measurableSet_singleton L)))

/-- Uniform approximation to a continuous path using the published
fixed-vertex convention bounds the approximation with the actual
open-visit convention by the same error. -/
theorem actual_open_visit_label_error_le
    (n : ℕ) (t : StrictFiniteTree 0) (Z : C(I,ℝ)) (ε : ℝ)
    (h : ∀ s : I, |(actualScaledLabels n t).eval s-Z s| ≤ ε) :
    ∀ s : I, |((n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue t s-Z s| ≤ ε := by
  let a := ((n:ℝ)+1)^(-(1/4:ℝ))
  intro s
  by_contra! hb
  have hOpen : IsOpen {u : I | ε < |a*actualOrdinaryContourLabelValue t s-Z u|} :=
    isOpen_lt continuous_const (continuous_const.sub Z.continuous).abs
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hOpen s hb
  obtain ⟨v,hv,hLv,hOff⟩ := actual_ordinary_label_near_open_visit t s r hr
  have hV := hBall (Metric.mem_ball.mpr hv)
  change ε < |a*actualOrdinaryContourLabelValue t s-Z v| at hV
  have hp := h v
  rw [actualScaledLabels_eval_open _ _ _ hOff,hLv] at hp
  exact hV.not_ge hp

end WP.V5.Brownian.BC.RawOrdinaryContour
