import Papers.WP.Proof.Local.PositiveTupleSplit.Sets

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.FixedTuple WP.V5.Local.CarrierPartition
open WP.V5.Local.SupportConjugation WP.V5.Local.RootClosed
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)

/-- The paper's ORIGINAL unoriented simple closed-geodesic catalogue. -/
abbrev SimpleCurve := {gamma : B.curves.Primitive // SimpleTrace B gamma}

include h in
lemma simpleCurve_countable : Countable (SimpleCurve B) := by
  let := sourcePrimitive_countable B.surface B.curves h
  infer_instance

lemma axis_class_eq_of_zpowers_eq (r q : PSLAxis (sourceGroup B.surface h))
    (he : Subgroup.zpowers (r.deck : PSL2)=Subgroup.zpowers (q.deck : PSL2)) :
    B.curves.classOf (axisToSource B.surface hc h r)=B.curves.classOf (axisToSource B.surface hc h q) := by
  have hm : (r.deck : PSL2)∈Subgroup.zpowers (q.deck : PSL2) := he ▸ Subgroup.mem_zpowers _
  have hr := WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse _ q.deck.property
    (primitive_axis_psl B h r) hm
  apply (B.curves.class_eq_iff _ _).mpr
  apply (conjugacy_transport B.surface h _ _).mp
  refine ⟨1,?_⟩
  simp only [one_mul,inv_one,mul_one]
  rcases hr with hr | hr
  · exact Or.inl (Subtype.ext hr.symm)
  · right
    apply Subtype.ext
    change (q.deck : PSL2)=(r.deck : PSL2)⁻¹
    rw [hr,inv_inv]

/-- The generated group is a based conjugate of the cyclic group of this
ONE original unoriented simple class. No independent carrier label is used. -/
def simpleClassTupleSubset (gamma : SimpleCurve B) (j : ℕ) :
    Set (PrimitiveDeckTuple (sourceGroup B.surface h) j) :=
  {a | ∃ r : PSLAxis (sourceGroup B.surface h),
    tupleGeneratedGroup (fun i => (a.val i : PSL2))=Subgroup.zpowers (r.deck : PSL2) ∧
    B.curves.classOf (axisToSource B.surface hc h r)=gamma.val}

lemma simple_class_tuple_mem_iff (j : ℕ) (a : PrimitiveDeckTuple (sourceGroup B.surface h) j) :
    a∈simpleCyclicTupleSubset B hc h j ↔ ∃ gamma : SimpleCurve B, a∈simpleClassTupleSubset B hc h gamma j := by
  constructor
  · rintro ⟨r,hH,hs⟩
    exact ⟨⟨B.curves.classOf (axisToSource B.surface hc h r),hs⟩,r,hH,rfl⟩
  · rintro ⟨gamma,r,hH,hclass⟩
    exact ⟨r,hH,hclass.symm ▸ gamma.property⟩

lemma simple_class_tuple_unique (j : ℕ) (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (gamma delta : SimpleCurve B) (hg : a∈simpleClassTupleSubset B hc h gamma j)
    (hd : a∈simpleClassTupleSubset B hc h delta j) : gamma=delta := by
  obtain ⟨r,hr,hgr⟩ := hg
  obtain ⟨q,hq,hdq⟩ := hd
  apply Subtype.ext
  exact hgr.symm.trans ((axis_class_eq_of_zpowers_eq B hc h r q (hr.symm.trans hq)).trans hdq)

lemma simpleClassTupleSubset_forward (gamma : SimpleCurve B) (j : ℕ)
    (g : Deck (sourceGroup B.surface h)) (a : PrimitiveDeckTuple (sourceGroup B.surface h) j)
    (ha : a∈simpleClassTupleSubset B hc h gamma j) :
    conjugateTuple (sourceGroup B.surface h) j g a∈simpleClassTupleSubset B hc h gamma j := by
  obtain ⟨r,hH,hclass⟩ := ha
  refine ⟨conjugateAxis _ g r,?_,?_⟩
  · change tupleGeneratedGroup (fun i => (g : PSL2)*(a.val i : PSL2)*(g : PSL2)⁻¹)=_
    rw [←tupleGeneratedGroup_conjugate,hH,MonoidHom.map_zpowers]
    rfl
  · rw [source_class_conjugate_axis B.surface hc B.curves h g r]
    exact hclass

lemma simpleClassTupleSubset_invariant (gamma : SimpleCurve B) (j : ℕ) :
    ConjugationInvariant (sourceGroup B.surface h) j (simpleClassTupleSubset B hc h gamma j) := by
  intro g a
  constructor
  · intro ha
    have hh := simpleClassTupleSubset_forward B hc h gamma j g⁻¹ (conjugateTuple _ j g a) ha
    have hi := (conjugateTupleEquiv (sourceGroup B.surface h) j g).left_inv a
    exact hi ▸ hh
  · exact simpleClassTupleSubset_forward B hc h gamma j g a

/-- Exact outer sum over original UNORIENTED simple geodesics. Both primitive
orientations belong to each class event; no second orientation index occurs. -/
theorem simple_tuple_class_partition (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (x : PSL2) :
    tupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j) f x =
      ∑' gamma : SimpleCurve B, tupleSum (sourceGroup B.surface h) R j
        (simpleClassTupleSubset B hc h gamma j) f x := by
  symm
  unfold tupleSum
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  by_cases ha : a∈simpleCyclicTupleSubset B hc h j
  · obtain ⟨gamma,hg⟩ := (simple_class_tuple_mem_iff B hc h j a).mp ha
    rw [tsum_eq_single gamma]
    · simp only [ha,hg,ite_true]
    · intro delta hne
      have hd : a∉simpleClassTupleSubset B hc h delta j := by
        intro hd
        exact hne (simple_class_tuple_unique B hc h j a delta gamma hd hg)
      simp only [hd,ite_false]
  · have hn (gamma : SimpleCurve B) : a∉simpleClassTupleSubset B hc h gamma j := by
      intro hg
      exact ha ((simple_class_tuple_mem_iff B hc h j a).mpr ⟨gamma,hg⟩)
    simp only [ha,hn,ite_false,tsum_zero]

/-- The original unoriented simple-class partition on ACTUAL frames. -/
theorem simple_quotient_class_partition (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (fr : FrameBundle (sourceGroup B.surface h)) :
    quotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
      (simpleCyclicTupleSubset_invariant B hc h j) f fr =
      ∑' gamma : SimpleCurve B, quotientTupleSum (sourceGroup B.surface h) R j
        (simpleClassTupleSubset B hc h gamma j) (simpleClassTupleSubset_invariant B hc h gamma j) f fr := by
  induction fr using Quotient.inductionOn with
  | h x => exact simple_tuple_class_partition B hc h R j f x

/-- Countability is derived from the exact source primitive dictionary;
Tonelli then gives the literal simple-geodesic indexed frame integrals. -/
theorem simple_class_frame_integral_partition (R : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j (simpleCyclicTupleSubset B hc h j)
      (simpleCyclicTupleSubset_invariant B hc h j) f fr ∂frameMeasure (sourceGroup B.surface h)) =
      ∑' gamma : SimpleCurve B, ∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j
        (simpleClassTupleSubset B hc h gamma j) (simpleClassTupleSubset_invariant B hc h gamma j) f fr
          ∂frameMeasure (sourceGroup B.surface h) := by
  let := simpleCurve_countable B h
  calc
    _ = ∫⁻ fr, ∑' gamma : SimpleCurve B, quotientTupleSum (sourceGroup B.surface h) R j
        (simpleClassTupleSubset B hc h gamma j) (simpleClassTupleSubset_invariant B hc h gamma j) f fr
          ∂frameMeasure (sourceGroup B.surface h) :=
      lintegral_congr (simple_quotient_class_partition B hc h R j f)
    _ = _ := lintegral_tsum (fun gamma => (measurable_quotientTupleSum (sourceGroup B.surface h) R j
      (simpleClassTupleSubset B hc h gamma j) (simpleClassTupleSubset_invariant B hc h gamma j) f hf).aemeasurable)

end WP.V5.Stage1.PositiveTupleSplit
