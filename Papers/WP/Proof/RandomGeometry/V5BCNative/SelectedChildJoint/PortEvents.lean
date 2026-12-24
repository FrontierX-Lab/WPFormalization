import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildJoint.Carrier

/-! OWN partition of the recorded-ACTUAL-child event by its unique large
black port, on the same finite array and literal total-size event. -/
noncomputable section
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot StarFactor ChildLaw MeasureTheory Set
open scoped ENNReal

theorem measurableSet_joint_inr_image (A : Set (CompleteDecoration × FiniteTree))
    (hA : MeasurableSet A) : MeasurableSet ((Sum.inr : _ → JointCemetery) '' A) := by
  apply measurableSet_sum_iff.mpr
  constructor
  · have he : (Sum.inl : Unit → JointCemetery) ⁻¹' (Sum.inr '' A)=∅ := by ext;simp
    rw [he]
    exact MeasurableSet.empty
  · have he : (Sum.inr : CompleteDecoration × FiniteTree → JointCemetery) ⁻¹'
        (Sum.inr '' A)=A := by ext;simp
    rw [he]
    exact hA

theorem jointCode_live_iff (n : ℕ) (d : FiniteForestSeed) (hs : forestLeafCount d=n)
    (A : Set (CompleteDecoration × FiniteTree)) :
    jointCode n d ∈ (Sum.inr : _ → JointCemetery) '' A ↔
      ∃ I : BlackPort d.1, n/2 < (d.2.2 I).1.numLeaves ∧
        (completeForPort d.1 I d.2,d.2.2 I) ∈ A := by
  classical
  by_cases hb : ∃ I : BlackPort d.1, n/2 < (d.2.2 I).1.numLeaves
  · obtain ⟨I,hI⟩ := hb
    rw [jointCode_of_big n d hs I hI]
    constructor
    · intro h
      exact ⟨I,hI,by simpa using h⟩
    · rintro ⟨J,hJ,hA⟩
      have he := bigChild_unique n d hs J I hJ hI
      subst J
      simpa using hA
  · have he : jointCode n d=Sum.inl () := by
      apply jointCodePorts_of_none
      intro I _ hI
      exact hb ⟨I,hI⟩
    rw [he]
    simp only [Set.mem_image,reduceCtorEq,and_false,exists_false,false_iff]
    rintro ⟨I,hI,_⟩
    exact hb ⟨I,hI⟩

def localJointTest (n : ℕ) (d : RootDecoration)
    (A : Set (CompleteDecoration × FiniteTree)) (I : BlackPort d.1) : Set (FiniteChildren d.1) :=
  (fun c => (completeForPort d.1 I (d.2,c),c I)) ⁻¹' A ∩ portEvent n d I

theorem measurableSet_localJointTest (n : ℕ) (d : RootDecoration)
    (A : Set (CompleteDecoration × FiniteTree)) (hA : MeasurableSet A) (I : BlackPort d.1) :
    MeasurableSet (localJointTest n d A I) :=
  (hA.preimage ((measurable_completeForPortChildren d I).prodMk (measurable_pi_apply I))).inter
    (measurableSet_portEvent n d I)

theorem localJointTest_disjoint (n : ℕ) (d : RootDecoration)
    (A : Set (CompleteDecoration × FiniteTree)) :
    Pairwise (fun I J => Disjoint (localJointTest n d A I) (localJointTest n d A J)) := by
  intro I J hne
  apply Set.disjoint_left.mpr
  intro c hI hJ
  exact hne (bigChild_unique n (⟨d.1,(d.2,c)⟩ : FiniteForestSeed) hI.2.1 I J hI.2.2 hJ.2.2)

theorem localJointTest_iUnion (n : ℕ) (d : RootDecoration)
    (A : Set (CompleteDecoration × FiniteTree)) :
    (⋃ I : BlackPort d.1, localJointTest n d A I)=
      {c : FiniteChildren d.1 | forestLeafCount ⟨d.1,(d.2,c)⟩=n ∧
        jointCode n ⟨d.1,(d.2,c)⟩ ∈ (Sum.inr : _ → JointCemetery) '' A} := by
  ext c
  simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨I,hI⟩
    exact ⟨hI.2.1,(jointCode_live_iff n _ hI.2.1 A).mpr ⟨I,hI.2.2,hI.1⟩⟩
  · rintro ⟨hs,hc⟩
    obtain ⟨I,hI,hA⟩ := (jointCode_live_iff n _ hs A).mp hc
    exact ⟨I,hA,hs,hI⟩

theorem localJointTest_measure (n : ℕ) (d : RootDecoration)
    (A : Set (CompleteDecoration × FiniteTree)) (hA : MeasurableSet A) :
    (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw))
      {c : FiniteChildren d.1 | forestLeafCount ⟨d.1,(d.2,c)⟩=n ∧
        jointCode n ⟨d.1,(d.2,c)⟩ ∈ (Sum.inr : _ → JointCemetery) '' A} =
      ∑' I : BlackPort d.1, portJointMeasure n d I A := by
  rw [←localJointTest_iUnion,measure_iUnion (localJointTest_disjoint n d A)
    (measurableSet_localJointTest n d A hA)]
  apply tsum_congr
  intro I
  rw [portJointMeasure,Measure.map_apply
    ((measurable_completeForPortChildren d I).prodMk (measurable_pi_apply I)) hA,
    Measure.restrict_apply (hA.preimage
      ((measurable_completeForPortChildren d I).prodMk (measurable_pi_apply I)))]
  rfl

/-- Literal residual-size identity for the actual recorded child, before
any probabilistic conditioning or resampling. -/
theorem actual_recorded_child_size (n : ℕ) (d : FiniteForestSeed)
    (hs : forestLeafCount d=n) (C : CompleteDecoration) (t : FiniteTree)
    (hc : jointCode n d=Sum.inr (C,t)) :
    t.1.numLeaves=n-completeSideMass C ∧ n/2 < n-completeSideMass C := by
  have hx : jointCode n d ∈ (Sum.inr : _ → JointCemetery) '' {(C,t)} := by
    rw [hc]
    exact ⟨(C,t),by simp,rfl⟩
  obtain ⟨I,hI,hpair⟩ := (jointCode_live_iff n d hs {(C,t)}).mp hx
  have hp : (completeForPort d.1 I d.2,d.2.2 I)=(C,t) := by
    simpa only [Set.mem_singleton_iff] using hpair
  obtain ⟨hC,ht⟩ := Prod.mk.inj hp
  subst C
  subst t
  have hsize := bigChild_size n d hs I
  exact ⟨hsize,hsize ▸ hI⟩

end WP.V5.Brownian.BC.SelectedChildJoint
