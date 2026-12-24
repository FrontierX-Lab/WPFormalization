import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalDictionary.OrderedPrefixKernel
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! Full strict-step support of the literal count/bind BC kernel.
The cell measurability/support proofs below reuse the exact short argument
of frozen ComponentAdmissible.NativeLaws, with no geometric imports. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.SourceConstruction
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open Common Common.Followup
open WP.V5.Brownian.TerminalDictionary

theorem measurableSet_strict_joint (s : Shape) :
    MeasurableSet {q : ℝ×Coordinates s | StrictAdmissible q.1 s q.2} := by
  induction s with
  | nil =>
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  | node u l r hl hr =>
    cases u
    have hL : Measurable (fun q : ℝ×Coordinates (.node () l r) =>
      ((firstAngles l r q.2).1,leftCoordinates l r q.2)) :=
      ((WP.V5.BC.measurable_firstAngles l r).fst.comp measurable_snd).prodMk
        ((WP.V5.BC.measurable_leftCoordinates l r).comp measurable_snd)
    have hR : Measurable (fun q : ℝ×Coordinates (.node () l r) =>
      ((firstAngles l r q.2).2,rightCoordinates l r q.2)) :=
      ((WP.V5.BC.measurable_firstAngles l r).snd.comp measurable_snd).prodMk
        ((WP.V5.BC.measurable_rightCoordinates l r).comp measurable_snd)
    have hA : Measurable (fun q : ℝ×Coordinates (.node () l r) => (firstAngles l r q.2).1) :=
      (WP.V5.BC.measurable_firstAngles l r).fst.comp measurable_snd
    have hB : Measurable (fun q : ℝ×Coordinates (.node () l r) => (firstAngles l r q.2).2) :=
      (WP.V5.BC.measurable_firstAngles l r).snd.comp measurable_snd
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_const hA).inter
      ((measurableSet_lt measurable_const hB).inter
      ((measurableSet_lt measurable_fst (hA.add hB)).inter
      ((measurableSet_lt (hA.add hB) measurable_const).inter
      ((hl.preimage hL).inter (hr.preimage hR)))))))

theorem measurableSet_strict (θ : ℝ) (s : Shape) :
    MeasurableSet {x : Coordinates s | StrictAdmissible θ s x} :=
  (measurableSet_strict_joint s).preimage (measurable_const.prodMk measurable_id)

theorem cellMeasure_ae_strict (θ : ℝ) (s : Shape) :
    ∀ᵐ x ∂cellMeasure θ s, StrictAdmissible θ s x := by
  rw [Common.Followup.cellMeasure_eq_strict]
  exact ae_restrict_mem (measurableSet_strict θ s)


theorem finiteTree_inclusion_embedding (s : Shape) :
    MeasurableEmbedding (Sigma.mk s : Coordinates s → FiniteTree) where
  injective := by intro a b h; exact eq_of_heq (Sigma.mk.inj h).2
  measurable := WP.V5.BC.measurable_sigma_inclusion s
  measurableSet_image' := by
    intro A hA
    change MeasurableSet[⨅ r : Shape, (inferInstance : MeasurableSpace (Coordinates r)).map (Sigma.mk r)] _
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro r
    change MeasurableSet ((Sigma.mk r : Coordinates r → FiniteTree) ⁻¹' (Sigma.mk s '' A))
    by_cases hr : r=s
    · subst r
      have hi : Function.Injective (Sigma.mk s : Coordinates s → FiniteTree) := by
        intro a b h
        exact eq_of_heq (Sigma.mk.inj h).2
      rw [hi.preimage_image]
      exact hA
    · have he : (Sigma.mk r : Coordinates r → FiniteTree) ⁻¹' (Sigma.mk s '' A)=∅ := by
        ext x
        constructor
        · rintro ⟨a,ha,h⟩
          exact hr (congrArg Sigma.fst h).symm
        · simp
      rw [he]
      exact MeasurableSet.empty

theorem measurableSet_finiteStrict_joint :
    MeasurableSet {q : ℝ×FiniteTree | StrictAdmissible q.1 q.2.1 q.2.2} := by
  have he : {q : ℝ×FiniteTree | StrictAdmissible q.1 q.2.1 q.2.2} =
      ⋃ s : Shape, (fun q : ℝ×Coordinates s => (q.1,(⟨s,q.2⟩ : FiniteTree))) ''
        {q | StrictAdmissible q.1 s q.2} := by
    ext q
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨q.2.1,⟨(q.1,q.2.2),h,by cases q; rfl⟩⟩
    · intro h
      obtain ⟨s,q,hq,rfl⟩ := mem_iUnion.mp h
      exact hq
  rw [he]
  apply MeasurableSet.iUnion
  intro s
  exact ((MeasurableEmbedding.id).prodMap (finiteTree_inclusion_embedding s)).measurableSet_image.mpr
    (measurableSet_strict_joint s)

theorem measurableSet_finiteStrict (θ : ℝ) :
    MeasurableSet {t : FiniteTree | StrictAdmissible θ t.1 t.2} :=
  measurableSet_finiteStrict_joint.preimage (measurable_const.prodMk measurable_id)

theorem criticalTreeMeasure_ae_strict (θ : ℝ) :
    ∀ᵐ t ∂criticalTreeMeasure θ, StrictAdmissible θ t.1 t.2 := by
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.mpr
  intro s
  apply Measure.ae_smul_measure
  apply (ae_map_iff (WP.V5.BC.measurable_sigma_inclusion s).aemeasurable
    (measurableSet_finiteStrict θ)).mpr
  exact cellMeasure_ae_strict θ s

lemma splitAngle_ae_strict (θ : ℝ) :
    ∀ᵐ ab ∂splitAngleMeasure θ,
      0<ab.1 ∧ 0<ab.2 ∧ θ<ab.1+ab.2 ∧ ab.1+ab.2<Real.pi := by
  have hfst : (volume : Measure (ℝ×ℝ)) {p | p.1=0}=0 := by
    rw [Measure.volume_eq_prod]
    have he : {p:ℝ×ℝ | p.1=0}={(0:ℝ)}×ˢ(univ:Set ℝ) := by ext p;simp
    rw [he,Measure.prod_prod];simp
  have hsnd : (volume : Measure (ℝ×ℝ)) {p | p.2=0}=0 := by
    rw [Measure.volume_eq_prod]
    have he : {p:ℝ×ℝ | p.2=0}=(univ:Set ℝ)×ˢ{(0:ℝ)} := by ext p;simp
    rw [he,Measure.prod_prod];simp
  have h1 : ∀ᵐ p:ℝ×ℝ ∂volume,p.1≠0 := by simpa [ae_iff] using hfst
  have h2 : ∀ᵐ p:ℝ×ℝ ∂volume,p.2≠0 := by simpa [ae_iff] using hsnd
  rw [splitAngleMeasure,ae_withDensity_iff (split_density_measurable θ)]
  filter_upwards [h1,h2] with ab ha hb hn
  have hd : 0≤ab.1 ∧ 0≤ab.2 ∧ θ<ab.1+ab.2 ∧ ab.1+ab.2<Real.pi := by
    by_contra h
    exact hn (by simp only [orientedSplitDensity,ite_eq_right h,ENNReal.ofReal_zero])
  exact ⟨lt_of_le_of_ne hd.1 ha.symm,lt_of_le_of_ne hd.2.1 hb.symm,hd.2.2⟩

lemma measurableSet_attachedValid (θ : ℝ) :
    MeasurableSet {q : (ℝ×ℝ)×FiniteTree |
      0<q.1.1 ∧ 0<q.1.2 ∧ θ<q.1.1+q.1.2 ∧ q.1.1+q.1.2<Real.pi ∧
      StrictAdmissible q.1.1 q.2.1 q.2.2} := by
  have hs : MeasurableSet {q:(ℝ×ℝ)×FiniteTree | StrictAdmissible q.1.1 q.2.1 q.2.2} :=
    measurableSet_finiteStrict_joint.preimage (measurable_fst.fst.prodMk measurable_snd)
  have hg : MeasurableSet {q : (ℝ×ℝ)×FiniteTree |
      0<q.1.1 ∧ 0<q.1.2 ∧ θ<q.1.1+q.1.2 ∧ q.1.1+q.1.2<Real.pi} := by measurability
  simpa only [Set.ofPred_and,Set.inter_assoc] using hg.inter hs

lemma measurableSet_validStep_joint :
    MeasurableSet {q : ℝ×SpineStep | ValidStep q.1 q.2} := by
  have hs : MeasurableSet {q:ℝ×SpineStep | StrictAdmissible (finiteType q.2) (sideTree q.2).1 (sideTree q.2).2} :=
    measurableSet_finiteStrict_joint.preimage
      (measurable_snd.snd.fst.fst.prodMk measurable_snd.snd.snd)
  have hg : MeasurableSet {q : ℝ×SpineStep |
      0<finiteType q.2 ∧ 0<continuationType q.2 ∧
      q.1<finiteType q.2+continuationType q.2 ∧
      finiteType q.2+continuationType q.2<Real.pi} := by
    unfold finiteType continuationType
    measurability
  simpa only [ValidStep,finiteType,continuationType,sideTree,Set.ofPred_and,Set.inter_assoc] using hg.inter hs

lemma attached_ae_valid (θ : ℝ) :
    ∀ᵐ q ∂((splitAngleMeasure θ).bind (fun ab =>
      (criticalTreeMeasure ab.1).map (fun t => (ab,t)))),
      0<q.1.1 ∧ 0<q.1.2 ∧ θ<q.1.1+q.1.2 ∧ q.1.1+q.1.2<Real.pi ∧
      StrictAdmissible q.1.1 q.2.1 q.2.2 := by
  rw [ae_iff]
  have hbad : MeasurableSet {q : (ℝ×ℝ)×FiniteTree |
      ¬(0<q.1.1 ∧ 0<q.1.2 ∧ θ<q.1.1+q.1.2 ∧ q.1.1+q.1.2<Real.pi ∧
      StrictAdmissible q.1.1 q.2.1 q.2.2)} := (measurableSet_attachedValid θ).compl
  rw [Measure.bind_apply hbad measurable_attachSideTree.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [splitAngle_ae_strict θ] with ab hab
  have hm : Measurable (fun t : FiniteTree => (ab,t)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hm hbad]
  apply ae_iff.mp
  filter_upwards [criticalTreeMeasure_ae_strict ab.1] with t ht
  exact ⟨hab.1,hab.2.1,hab.2.2.1,hab.2.2.2,ht⟩

lemma spineStep_ae_valid (θ : ℝ) : ∀ᵐ s ∂spineStepMeasure θ,ValidStep θ s := by
  have hm : MeasurableSet {s:SpineStep | ValidStep θ s} := measurableSet_validStep_joint.preimage
    (measurable_const.prodMk measurable_id)
  have hbad : MeasurableSet {s:SpineStep | ¬ValidStep θ s} := hm.compl
  rw [ae_iff,spineStepMeasure,Measure.prod_def,
    Measure.bind_apply hbad (measurable_of_countable _).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro b
  change (Measure.map (Prod.mk b) ((splitAngleMeasure θ).bind (fun ab =>
    (criticalTreeMeasure ab.1).map (fun t => (ab,t))))) {s : SpineStep | ¬ValidStep θ s} = 0
  rw [Measure.map_apply (measurable_prodMk_left : Measurable (Prod.mk b : ((ℝ×ℝ)×FiniteTree) → SpineStep)) hbad]
  exact ae_iff.mp (attached_ae_valid θ)

end WP.V5.Brownian.BC.SourceConstruction
