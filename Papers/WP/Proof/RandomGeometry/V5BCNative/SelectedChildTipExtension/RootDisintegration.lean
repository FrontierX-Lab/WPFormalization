import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildTipExtension.ForestLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.RefreshAlgebra

/-! Actual full recorded joint law and its auxiliary-tip root image,
including the exact original cemetery mass. -/
noncomputable section
namespace WP.V5.Brownian.BC.SelectedChildTipExtension
open Common VertexRoot StarFactor ChildLaw SelectedChildJoint ResidualChildPrefixKernel
open WholePrefixCoupling MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

def rootOfJoint : JointCemetery → CompleteWithCemetery := Sum.map id Prod.fst

theorem measurable_rootOfJoint : Measurable rootOfJoint := measurable_id.sumMap measurable_fst

def retainedRootTipKernel : Kernel JointCemetery (CompleteWithCemetery × MarkedCemetery) :=
  (Kernel.deterministic rootOfJoint measurable_rootOfJoint) ×ₖ recordedTipKernel

def recordedRootTipLaw (n : ℕ) : Measure (CompleteWithCemetery × MarkedCemetery) :=
  retainedRootTipKernel ∘ₘ recordedJointLaw n

lemma retainedRootTipKernel_eq_map (q : JointCemetery) :
    retainedRootTipKernel q=(recordedTipKernel q).map (Prod.mk (rootOfJoint q)) := by
  ext A hA
  rw [retainedRootTipKernel,Kernel.deterministic_prod_apply' measurable_rootOfJoint _ q hA,
    Measure.map_apply (f := Prod.mk (rootOfJoint q)) (measurable_const.prodMk measurable_id) hA]

/-- Exact small root/marked-child image of the SAME original whole forest
extension, with every original forest coordinate still in its first marginal. -/
theorem actual_tipForestLaw_root_image (n : ℕ) :
    (tipForestLaw n).map (fun p => (completeCode n p.1,p.2))=recordedRootTipLaw n := by
  have hf : Measurable (fun p : FiniteForestSeed × MarkedCemetery =>
      (completeCode n p.1,p.2)) :=
    ((measurable_completeCode n).comp measurable_fst).prodMk measurable_snd
  rw [tipForestLaw,Measure.map_comp _ _ hf,recordedRootTipLaw,recordedJointLaw,
    ←kernel_comap_comp_map _ _ _ (measurable_jointCode n)]
  congr 1
  funext d
  ext A hA
  rw [Kernel.map_apply' _ hf _ hA,retainedForestTipKernel_eq_map,
    Measure.map_apply (f := Prod.mk d) (measurable_const.prodMk measurable_id) (hf hA),
    Kernel.comap_apply,retainedRootTipKernel_eq_map,
    Measure.map_apply (f := Prod.mk (rootOfJoint (jointCode n d)))
      (measurable_const.prodMk measurable_id) hA]
  change (recordedTipKernel (jointCode n d))
    ((fun m => (completeCode n d,m)) ⁻¹' A)=
    (recordedTipKernel (jointCode n d)) ((fun m => (rootOfJoint (jointCode n d),m)) ⁻¹' A)
  rw [show rootOfJoint (jointCode n d)=completeCode n d from jointCode_forget n d]

lemma measurableSet_joint_cemetery : MeasurableSet ({Sum.inl ()} : Set JointCemetery) := by
  apply measurableSet_sum_iff.mpr
  constructor
  · simp
  · have he : (Sum.inr : CompleteDecoration × FiniteTree → JointCemetery) ⁻¹' {Sum.inl ()}=∅ := by
      ext q;simp
    rw [he]
    exact MeasurableSet.empty

/-- The ACTUAL scan has exactly the same cemetery mass as completeCode. -/
theorem actual_recordedJointLaw_cemetery (n : ℕ) :
    recordedJointLaw n {Sum.inl ()}=rootCemeteryMass n := by
  have h := congrArg (fun μ : Measure CompleteWithCemetery => μ {Sum.inl ()})
    (actual_recordedJointLaw_forget n)
  change ((recordedJointLaw n).map rootOfJoint) {Sum.inl ()}=_ at h
  rw [Measure.map_apply measurable_rootOfJoint measurableSet_cemetery] at h
  have he : rootOfJoint ⁻¹' {Sum.inl ()}=({Sum.inl ()} : Set JointCemetery) := by
    ext q;cases q <;> simp [rootOfJoint]
  rw [he,finiteCompleteLaw_cemetery] at h
  exact h

/-- Full selected-child joint law: exact live joint plus original cemetery.
This is a finite-array identity, independent of any probability premise. -/
theorem actual_recordedJointLaw_full (n : ℕ) :
    recordedJointLaw n=(finiteLiveJointLaw n).map Sum.inr +
      rootCemeteryMass n • Measure.dirac (Sum.inl ()) := by
  classical
  ext A hA
  have hI := measurableSet_joint_inr_image (Sum.inr ⁻¹' A) (hA.preimage measurable_inr)
  have hd : Disjoint (if Sum.inl () ∈ A then ({Sum.inl ()} : Set JointCemetery) else ∅)
      ((Sum.inr : CompleteDecoration × FiniteTree → JointCemetery) '' (Sum.inr ⁻¹' A)) := by
    by_cases h : Sum.inl () ∈ A <;> simp [h]
  have hdecomp : A=(if Sum.inl () ∈ A then {Sum.inl ()} else ∅) ∪
      ((Sum.inr : CompleteDecoration × FiniteTree → JointCemetery) '' (Sum.inr ⁻¹' A)) := by
    ext q
    cases q with
    | inl u =>
      cases u
      by_cases h : Sum.inl () ∈ A
      · constructor
        · intro _
          left
          rw [ite_eq_left h]
          exact Set.mem_singleton (Sum.inl () : JointCemetery)
        · intro _
          exact h
      · constructor
        · intro hx
          exact False.elim (h hx)
        · rintro (hl | hr)
          · rw [ite_eq_right h] at hl
            exact False.elim hl
          · obtain ⟨w,_,he⟩ := hr
            cases he
    | inr q =>
      constructor
      · intro hq
        right
        exact ⟨q,hq,rfl⟩
      · rintro (hl | hr)
        · by_cases h : Sum.inl () ∈ A
          · rw [ite_eq_left h] at hl
            have he : (Sum.inr q : JointCemetery)=Sum.inl () := Set.mem_singleton_iff.mp hl
            cases he
          · rw [ite_eq_right h] at hl
            exact False.elim hl
        · obtain ⟨w,hw,he⟩ := hr
          exact he ▸ hw
  calc
    recordedJointLaw n A=(if Sum.inl () ∈ A then rootCemeteryMass n else 0)+
        recordedJointLaw n ((Sum.inr : CompleteDecoration × FiniteTree → JointCemetery) ''
          (Sum.inr ⁻¹' A)) := by
      conv_lhs => rw [hdecomp]
      rw [measure_union hd hI]
      by_cases h : Sum.inl () ∈ A <;> simp [h,actual_recordedJointLaw_cemetery]
    _ = _ := by
      rw [actual_recordedJointLaw_live n _ (hA.preimage measurable_inr),Measure.add_apply,
        Measure.map_apply measurable_inr hA,Measure.smul_apply,smul_eq_mul,
        Measure.dirac_apply' _ hA]
      by_cases h : Sum.inl () ∈ A <;> simp [h,add_comm]

lemma retainedRootTipKernel_cemetery : retainedRootTipKernel (Sum.inl ())=
    Measure.dirac ((Sum.inl () : CompleteWithCemetery),(Sum.inl () : MarkedCemetery)) := by
  rw [retainedRootTipKernel_eq_map]
  change (Measure.dirac (Sum.inl () : MarkedCemetery)).map
    (Prod.mk (Sum.inl () : CompleteWithCemetery))=_
  exact Measure.map_dirac' (measurable_const.prodMk measurable_id) _

/-- Exact marked-root law with its actual conditional child kernel and
all original cemetery mass, before any limiting/coupling operation. -/
theorem actual_recordedRootTipLaw_full (n : ℕ) :
    recordedRootTipLaw n=
      ((retainedRootTipKernel.comap Sum.inr measurable_inr) ∘ₘ finiteLiveJointLaw n)+
      rootCemeteryMass n • Measure.dirac
        ((Sum.inl () : CompleteWithCemetery),(Sum.inl () : MarkedCemetery)) := by
  rw [recordedRootTipLaw,actual_recordedJointLaw_full,Measure.comp_add,
    ←kernel_comap_comp_map _ _ Sum.inr measurable_inr]
  congr 1
  change (rootCemeteryMass n • Measure.dirac (Sum.inl () : JointCemetery)).bind
    retainedRootTipKernel=_
  rw [Measure.bind_smul _ _ retainedRootTipKernel.measurable.aemeasurable,
    Measure.dirac_bind retainedRootTipKernel.measurable,retainedRootTipKernel_cemetery]

/-- The original actual-child conditional kernel is retained BEFORE the
auxiliary tip is attached. No conditional-law field is assumed. -/
theorem actual_recordedRootTipLaw_conditional (n : ℕ) :
    recordedRootTipLaw n=
      (((retainedRootTipKernel.comap Sum.inr measurable_inr) ∘ₖ retainedChildKernel n) ∘ₘ
        ((rootNormalizer n)⁻¹ • allPortsLiveLaw n))+
      rootCemeteryMass n • Measure.dirac
        ((Sum.inl () : CompleteWithCemetery),(Sum.inl () : MarkedCemetery)) := by
  rw [actual_recordedRootTipLaw_full,finiteLiveJointLaw_conditional_child,Measure.comp_assoc]

/-- On a genuinely positive remaining size, the SAME conditional marked
child kernel is exactly the original uniformly tip-marked finite-size law. -/
theorem actual_live_marked_kernel_fixed (n : ℕ) (C : CompleteDecoration)
    (hp : 0 < n-completeSideMass C) :
    ((retainedRootTipKernel.comap Sum.inr measurable_inr) ∘ₖ retainedChildKernel n) C=
      (fixedSizeMarkedTreeMeasure (Real.pi/2) (n-completeSideMass C)).map
        (fun t => ((Sum.inr C : CompleteWithCemetery),(Sum.inr t : MarkedCemetery))) := by
  have hr : retainedChildKernel n C=(remainingChildKernel n C).map (Prod.mk C) := by
    ext A hA
    rw [retainedChildKernel,Kernel.id_prod_apply' _ C hA,
      Measure.map_apply (f := Prod.mk C) (measurable_const.prodMk measurable_id) hA]
  have htag : Measurable (fun t : MarkedFiniteTree =>
      ((Sum.inr C : CompleteWithCemetery),(Sum.inr t : MarkedCemetery))) :=
    measurable_const.prodMk measurable_inr
  change (retainedChildKernel n C).bind
    (retainedRootTipKernel.comap Sum.inr measurable_inr)=_
  rw [hr,AreaPointAugmentation.bind_after_map _ (Prod.mk C) _
    (measurable_const.prodMk measurable_id)
    (retainedRootTipKernel.comap Sum.inr measurable_inr).measurable]
  have hi (t : FiniteTree) :
      (retainedRootTipKernel.comap Sum.inr measurable_inr) (C,t)=
        (Geometry.attachUniformTip t).map
          (fun t => ((Sum.inr C : CompleteWithCemetery),(Sum.inr t : MarkedCemetery))) := by
    rw [Kernel.comap_apply,retainedRootTipKernel_eq_map]
    change ((Geometry.attachUniformTip t).map Sum.inr).map
      (Prod.mk (Sum.inr C : CompleteWithCemetery))=_
    exact Measure.map_map (f := (Sum.inr : MarkedFiniteTree → MarkedCemetery))
      (g := Prod.mk (Sum.inr C : CompleteWithCemetery))
      (measurable_const.prodMk measurable_id) measurable_inr
  have he : (fun t : FiniteTree =>
      (retainedRootTipKernel.comap Sum.inr measurable_inr) (C,t))=
      fun t => (Geometry.attachUniformTip t).map
        (fun t => ((Sum.inr C : CompleteWithCemetery),(Sum.inr t : MarkedCemetery))) := funext hi
  rw [he,←AreaPointAugmentation.map_after_bind _ Geometry.attachUniformTip _
    Geometry.measurable_attachUniformTip htag]
  change ((conditionedChild (n-completeSideMass C)).bind Geometry.attachUniformTip).map _=_
  rw [conditionedChild_eq_fixedSize _ hp,Geometry.fixedSizeTreeMeasure_attachUniformTip]

/-- The live complete-root measure really has a POSITIVE residual size;
this is proved from the actual recorded finite child, not assumed. -/
theorem actual_finiteLiveJoint_residual_positive (n : ℕ) :
    ∀ᵐ p ∂finiteLiveJointLaw n, 0 < n-completeSideMass p.1 := by
  rw [ae_iff]
  have hB : MeasurableSet {p : CompleteDecoration × FiniteTree |
      ¬ 0 < n-completeSideMass p.1} :=
    (measurableSet_lt measurable_const
      (measurable_const.sub (measurable_completeSideMass.comp measurable_fst))).compl
  rw [←actual_recordedJointLaw_live n _ hB,recordedJointLaw,
    Measure.map_apply (measurable_jointCode n) (measurableSet_joint_inr_image _ hB),
    finiteConditionedForestLaw,Measure.smul_apply,
    Measure.restrict_apply ((measurableSet_joint_inr_image _ hB).preimage
      (measurable_jointCode n))]
  have he : (jointCode n ⁻¹' ((Sum.inr : CompleteDecoration × FiniteTree → JointCemetery) ''
      {p : CompleteDecoration × FiniteTree | ¬ 0 < n-completeSideMass p.1})) ∩
      {d : FiniteForestSeed | forestLeafCount d=n}=∅ := by
    ext d
    constructor
    · rintro ⟨hm,hs⟩
      obtain ⟨p,hp,hcode⟩ := hm
      have hsize := actual_recorded_child_size n d hs p.1 p.2 hcode.symm
      exact False.elim (hp (Nat.lt_of_le_of_lt (Nat.zero_le _) hsize.2))
    · intro hfalse
      exact False.elim hfalse
  rw [he,measure_empty,smul_zero]

theorem actual_normalized_live_residual_positive (n : ℕ) :
    ∀ᵐ C ∂((rootNormalizer n)⁻¹ • allPortsLiveLaw n), 0 < n-completeSideMass C := by
  rw [←finiteLiveJointLaw_first]
  apply (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_lt measurable_const (measurable_const.sub measurable_completeSideMass))).mpr
  exact actual_finiteLiveJoint_residual_positive n

/-- Exact full complete-root measure decomposition, derived from the
actual recorded joint law and its forgetful map, without moment premises. -/
theorem actual_finiteCompleteLaw_live_decomposition (n : ℕ) :
    finiteCompleteLaw n=
      (((rootNormalizer n)⁻¹ • allPortsLiveLaw n).map Sum.inr)+
      rootCemeteryMass n • Measure.dirac (Sum.inl ()) := by
  have he := congrArg (fun μ : Measure JointCemetery => μ.map rootOfJoint)
    (actual_recordedJointLaw_full n)
  rw [show (recordedJointLaw n).map rootOfJoint=finiteCompleteLaw n from
      actual_recordedJointLaw_forget n,
    Measure.map_add _ _ measurable_rootOfJoint,Measure.map_map measurable_rootOfJoint measurable_inr,
    Measure.map_smul _ measurable_rootOfJoint.aemeasurable,
    Measure.map_dirac' measurable_rootOfJoint] at he
  have hl : (finiteLiveJointLaw n).map (rootOfJoint ∘ Sum.inr)=
      (((rootNormalizer n)⁻¹ • allPortsLiveLaw n).map Sum.inr) := by
    rw [←finiteLiveJointLaw_first,Measure.map_map measurable_inr measurable_fst]
    rfl
  rw [hl] at he
  exact he

/-- OWN finite conditional-law criterion for the next real gluing step.
Its kernel premises are the exact first marginals already constructed by
ResidualChildPrefixKernel, and will be discharged by that actual kernel.
No source/interface field or external conditional-law input is introduced. -/
theorem actual_root_tip_law_of_actual_first_kernel (n : ℕ)
    (κ : Kernel CompleteWithCemetery MarkedCemetery) [IsMarkovKernel κ]
    (hzero : κ (Sum.inl ())=Measure.dirac (Sum.inl ()))
    (hlive : ∀ C : CompleteDecoration, 0 < n-completeSideMass C →
      κ (Sum.inr C)=(fixedSizeMarkedTreeMeasure (Real.pi/2) (n-completeSideMass C)).map Sum.inr) :
    recordedRootTipLaw n=(Kernel.id ×ₖ κ) ∘ₘ finiteCompleteLaw n := by
  have hleft : (Kernel.id ×ₖ κ) (Sum.inl ())=
      Measure.dirac ((Sum.inl () : CompleteWithCemetery),(Sum.inl () : MarkedCemetery)) := by
    rw [Kernel.prod_apply,Kernel.id_apply,hzero,Measure.dirac_prod_dirac]
  rw [actual_recordedRootTipLaw_conditional,actual_finiteCompleteLaw_live_decomposition,
    Measure.comp_add,←kernel_comap_comp_map _ _ Sum.inr measurable_inr]
  have hs : (Kernel.id ×ₖ κ) ∘ₘ (rootCemeteryMass n • Measure.dirac (Sum.inl ()))=
      rootCemeteryMass n • Measure.dirac
        ((Sum.inl () : CompleteWithCemetery),(Sum.inl () : MarkedCemetery)) := by
    rw [Measure.bind_smul _ _ (Kernel.id ×ₖ κ).measurable.aemeasurable,
      Measure.dirac_bind (Kernel.id ×ₖ κ).measurable,hleft]
  rw [hs]
  congr 1
  apply Measure.comp_congr
  filter_upwards [actual_normalized_live_residual_positive n] with C hp
  rw [actual_live_marked_kernel_fixed n C hp,Kernel.comap_apply]
  ext A hA
  rw [Kernel.id_prod_apply' _ (Sum.inr C) hA,hlive C hp,
    Measure.map_apply measurable_inr (measurable_prodMk_left hA),
    Measure.map_apply (measurable_const.prodMk measurable_inr) hA]
  rfl

end WP.V5.Brownian.BC.SelectedChildTipExtension
