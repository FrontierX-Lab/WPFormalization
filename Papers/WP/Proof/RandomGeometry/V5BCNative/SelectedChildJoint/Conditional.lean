import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildJoint.PortEvents

/-! The true finite forest's recorded ACTUAL large child has the exact
size-(n-M) law. The identity is proved from disjoint finite array events;
it is not a conditional-law field or an independent replacement model. -/
noncomputable section
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot StarFactor ChildLaw MeasureTheory Set
open scoped ENNReal

def recordedJointLaw (n : ℕ) : Measure JointCemetery :=
  (finiteConditionedForestLaw n).map (jointCode n)

lemma allPortsJointLaw_eq_finite_joint_event (n : ℕ)
    (A : Set (CompleteDecoration × FiniteTree)) (hA : MeasurableSet A) :
    allPortsJointLaw n A=finiteForestLaw
      {d | forestLeafCount d=n ∧ jointCode n d ∈ (Sum.inr : _ → JointCemetery) '' A} := by
  have hE : MeasurableSet {d : FiniteForestSeed | forestLeafCount d=n ∧
      jointCode n d ∈ (Sum.inr : _ → JointCemetery) '' A} :=
    (measurableSet_forestSize n).inter
      ((measurableSet_joint_inr_image A hA).preimage (measurable_jointCode n))
  rw [allPortsJointLaw,Measure.bind_apply hA (measurable_attachJointPorts n).aemeasurable,
    finiteForestLaw,Measure.bind_apply hE measurable_attachOrdinaryChildren.aemeasurable]
  apply lintegral_congr
  intro d
  have hm : Measurable (fun c : FiniteChildren d.1 => (⟨d.1,(d.2,c)⟩ : FiniteForestSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp (measurable_const.prodMk measurable_id)
  rw [attachJointPorts,Measure.sum_apply _ hA,attachOrdinaryChildren,Measure.map_apply hm hE]
  exact (localJointTest_measure n d A hA).symm

/-- Full joint law of complete decoration AND the actual child found in
its same forest, before any resampling. All integer n, measure-level. -/
theorem actual_recordedJointLaw_live (n : ℕ) (A : Set (CompleteDecoration × FiniteTree))
    (hA : MeasurableSet A) :
    recordedJointLaw n ((Sum.inr : _ → JointCemetery) '' A)=finiteLiveJointLaw n A := by
  have hI := measurableSet_joint_inr_image A hA
  rw [recordedJointLaw,Measure.map_apply (measurable_jointCode n) hI,
    finiteConditionedForestLaw,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (hI.preimage (measurable_jointCode n)),
    finiteLiveJointLaw,Measure.smul_apply,smul_eq_mul,allPortsJointLaw_eq_finite_joint_event n A hA]
  congr 1
  congr 1
  ext d
  simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_ofPred_eq,and_comm]

/-- The SAME recorded actual child can now be resampled by the exact
remaining-child kernel, which literally uses conditionedChild(n-M).
This is an equality of joint measures on every Borel window. -/
theorem actual_recordedJointLaw_conditional_child (n : ℕ)
    (A : Set (CompleteDecoration × FiniteTree)) (hA : MeasurableSet A) :
    recordedJointLaw n ((Sum.inr : _ → JointCemetery) '' A)=
      (((rootNormalizer n)⁻¹ • allPortsLiveLaw n).bind (retainedChildKernel n)) A := by
  rw [actual_recordedJointLaw_live n A hA,finiteLiveJointLaw_conditional_child]

/-- Forgetting the actual selected child yields exactly the original
complete-decoration/cemetery law, including all failure mass. -/
theorem actual_recordedJointLaw_forget (n : ℕ) :
    (recordedJointLaw n).map (Sum.map id Prod.fst)=finiteCompleteLaw n := by
  have hm : Measurable (Sum.map (id : Unit → Unit) (Prod.fst : CompleteDecoration × FiniteTree → _)) :=
    measurable_id.sumMap measurable_fst
  rw [recordedJointLaw,Measure.map_map hm (measurable_jointCode n),finiteCompleteLaw]
  congr 1
  funext d
  exact jointCode_forget n d

end WP.V5.Brownian.BC.SelectedChildJoint
