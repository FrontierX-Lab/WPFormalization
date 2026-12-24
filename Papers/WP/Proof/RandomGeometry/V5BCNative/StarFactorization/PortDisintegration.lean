import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.ChildSplit
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.LeafSlices

/-! Exact finite-product disintegration at one actual large black child.
The omitted tree is integrated using its actual pi/2 size mass f_m. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

def otherDecoration (d : RootDecoration) (I : BlackPort d.1) (c : OtherChildren d.1 I) :
    CompleteDecoration := ⟨d.1,(d.2,⟨I,c⟩)⟩

theorem measurable_otherDecoration (d : RootDecoration) (I : BlackPort d.1) :
    Measurable (otherDecoration d I) := by
  exact (WP.V5.BC.measurable_sigma_inclusion d.1).comp
    (measurable_const.prodMk (WP.V5.BC.measurable_sigma_inclusion I))

def splitPortEvent (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    Set (FiniteTree × OtherChildren d.1 I) :=
  {q | q.1.1.numLeaves + completeSideMass (otherDecoration d I q.2) = n ∧
    n/2 < q.1.1.numLeaves}

theorem measurableSet_splitPortEvent (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    MeasurableSet (splitPortEvent n d I) := by
  have ht : Measurable (fun q : FiniteTree × OtherChildren d.1 I => q.1.1.numLeaves) :=
    measurable_nonrootLeaves.comp measurable_fst
  have hM : Measurable (fun q : FiniteTree × OtherChildren d.1 I =>
      completeSideMass (otherDecoration d I q.2)) :=
    measurable_completeSideMass.comp ((measurable_otherDecoration d I).comp measurable_snd)
  exact ((ht.add hM) (measurableSet_singleton n)).inter
    (measurableSet_lt measurable_const ht)

def splitPortLiveMeasure (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) : Measure CompleteDecoration :=
  ((ordinaryChildLaw.prod (Measure.pi (fun _ : OtherPort d.1 I => ordinaryChildLaw))).restrict
    (splitPortEvent n d I)).map (fun q => otherDecoration d I q.2)

theorem splitPortLiveMeasure_eq (n : ℕ) (d : RootDecoration) (I : BlackPort d.1) :
    splitPortLiveMeasure n d I = (completeAtPort d I).withDensity (sideLikelihood n) := by
  classical
  have hm := measurable_otherDecoration d I
  have hp : Measurable (fun q : FiniteTree × OtherChildren d.1 I => otherDecoration d I q.2) :=
    hm.comp measurable_snd
  ext A hA
  rw [splitPortLiveMeasure,Measure.map_apply hp hA,
    Measure.restrict_apply (hA.preimage hp),
    Measure.prod_apply_symm ((hA.preimage hp).inter (measurableSet_splitPortEvent n d I)),
    withDensity_apply _ hA]
  change _ = ∫⁻ x in A, sideLikelihood n x ∂((Measure.pi
    (fun _ : OtherPort d.1 I => ordinaryChildLaw)).map (otherDecoration d I))
  rw [setLIntegral_map hA (measurable_sideLikelihood n) hm,
    ← lintegral_indicator (hA.preimage hm)]
  apply lintegral_congr
  intro c
  by_cases ha : otherDecoration d I c ∈ A
  · rw [Set.indicator_of_mem (s := otherDecoration d I ⁻¹' A) (a := c) ha]
    have he : (fun t : FiniteTree => (t,c)) ⁻¹'
        ((fun q : FiniteTree × OtherChildren d.1 I => otherDecoration d I q.2) ⁻¹' A ∩
          splitPortEvent n d I) =
        {t : FiniteTree | t.1.numLeaves + completeSideMass (otherDecoration d I c) = n ∧
          n/2 < t.1.numLeaves} := by
      ext t
      simp only [Set.mem_preimage,Set.mem_inter_iff,splitPortEvent,Set.mem_setOf_eq,ha,true_and]
    rw [he]
    exact ordinaryChild_large_leaf_slice n _
  · rw [Set.indicator_of_notMem (s := otherDecoration d I ⁻¹' A) (a := c) ha]
    have he : (fun t : FiniteTree => (t,c)) ⁻¹'
        ((fun q : FiniteTree × OtherChildren d.1 I => otherDecoration d I q.2) ⁻¹' A ∩
          splitPortEvent n d I) = ∅ := by
      ext t
      simp [ha]
    rw [he,measure_empty]

end WP.V5.Brownian.BC.StarFactor
