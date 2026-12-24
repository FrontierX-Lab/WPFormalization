import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.PortLive

/-! Disjointness of the actual large-child events, and their exact relation
to the measurable complete-decoration/cemetery algorithm. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

theorem measurableSet_inr_image (A : Set CompleteDecoration) (hA : MeasurableSet A) :
    MeasurableSet ((Sum.inr : CompleteDecoration → CompleteWithCemetery) '' A) := by
  apply measurableSet_sum_iff.mpr
  constructor
  · have he : (Sum.inl : Unit → CompleteWithCemetery) ⁻¹' (Sum.inr '' A) = ∅ := by ext; simp
    rw [he]
    exact MeasurableSet.empty
  · have he : (Sum.inr : CompleteDecoration → CompleteWithCemetery) ⁻¹' (Sum.inr '' A) = A := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        exact (Sum.inr_injective he) ▸ hy
      · intro hx
        exact ⟨x,hx,rfl⟩
    rw [he]
    exact hA

theorem completeCode_live_iff (n : ℕ) (d : FiniteForestSeed) (hsize : forestLeafCount d = n)
    (A : Set CompleteDecoration) :
    completeCode n d ∈ (Sum.inr : CompleteDecoration → CompleteWithCemetery) '' A ↔
      ∃ I : BlackPort d.1, n/2 < (d.2.2 I).1.numLeaves ∧ completeForPort d.1 I d.2 ∈ A := by
  classical
  by_cases hb : ∃ I : BlackPort d.1, n/2 < (d.2.2 I).1.numLeaves
  · obtain ⟨I,hI⟩ := hb
    rw [completeCode_of_big n d hsize I hI]
    constructor
    · intro h
      exact ⟨I,hI,by simpa using h⟩
    · rintro ⟨J,hJ,hA⟩
      have he := bigChild_unique n d hsize J I hJ hI
      subst J
      simpa using hA
  · have he : completeCode n d = Sum.inl () := by
      apply completeCodePorts_of_none
      intro I _ hI
      exact hb ⟨I,hI⟩
    rw [he]
    simp only [Set.mem_image,Sum.inr.injEq,reduceCtorEq,and_false,exists_false,false_iff]
    rintro ⟨I,hI,_⟩
    exact hb ⟨I,hI⟩

def localPortTest (n : ℕ) (d : RootDecoration) (A : Set CompleteDecoration)
    (I : BlackPort d.1) : Set (FiniteChildren d.1) :=
  (fun c => completeForPort d.1 I (d.2,c)) ⁻¹' A ∩ portEvent n d I

theorem measurableSet_localPortTest (n : ℕ) (d : RootDecoration) (A : Set CompleteDecoration)
    (hA : MeasurableSet A) (I : BlackPort d.1) : MeasurableSet (localPortTest n d A I) := by
  have hm := measurable_completeForPortChildren d I
  exact (hA.preimage hm).inter (measurableSet_portEvent n d I)

theorem localPortTest_disjoint (n : ℕ) (d : RootDecoration) (A : Set CompleteDecoration) :
    Pairwise (fun I J => Disjoint (localPortTest n d A I) (localPortTest n d A J)) := by
  intro I J hne
  apply Set.disjoint_left.mpr
  intro c hI hJ
  have h := bigChild_unique n (⟨d.1,(d.2,c)⟩ : FiniteForestSeed)
    hI.2.1 I J hI.2.2 hJ.2.2
  exact hne h

theorem localPortTest_iUnion (n : ℕ) (d : RootDecoration) (A : Set CompleteDecoration) :
    (⋃ I : BlackPort d.1, localPortTest n d A I) =
      {c : FiniteChildren d.1 | forestLeafCount ⟨d.1,(d.2,c)⟩ = n ∧
        completeCode n ⟨d.1,(d.2,c)⟩ ∈ (Sum.inr : CompleteDecoration → CompleteWithCemetery) '' A} := by
  ext c
  simp only [Set.mem_iUnion,Set.mem_setOf_eq]
  constructor
  · rintro ⟨I,hI⟩
    exact ⟨hI.2.1,(completeCode_live_iff n _ hI.2.1 A).mpr ⟨I,hI.2.2,hI.1⟩⟩
  · rintro ⟨hs,hc⟩
    obtain ⟨I,hI,hA⟩ := (completeCode_live_iff n _ hs A).mp hc
    exact ⟨I,hA,hs,hI⟩

theorem localPortTest_measure (n : ℕ) (d : RootDecoration) (A : Set CompleteDecoration)
    (hA : MeasurableSet A) :
    (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw))
      {c : FiniteChildren d.1 | forestLeafCount ⟨d.1,(d.2,c)⟩ = n ∧
        completeCode n ⟨d.1,(d.2,c)⟩ ∈ (Sum.inr : CompleteDecoration → CompleteWithCemetery) '' A} =
      ∑' I : BlackPort d.1, portLiveMeasure n d I A := by
  rw [← localPortTest_iUnion,measure_iUnion (localPortTest_disjoint n d A)
    (measurableSet_localPortTest n d A hA)]
  apply tsum_congr
  intro I
  rw [portLiveMeasure,Measure.map_apply
    (measurable_completeForPortChildren d I) hA,
    Measure.restrict_apply (hA.preimage
      (measurable_completeForPortChildren d I))]
  rfl

end WP.V5.Brownian.BC.StarFactor
