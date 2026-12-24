import Papers.WP.Proof.RandomGeometry.V5BCNative.ConditionedChild.All

/-! The actual fixed-root convolution envelope begins with one genuine black
port. Its exact sum-size event, with ANY nonroot-size window, is bounded by
that same ordinary child law's size masses. No arbitrary probability model. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.RootEnvelope
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw

theorem ordinary_slice_bound (n M : ℕ) (A : ℕ → Prop) (B : ℝ≥0∞)
    (hB : ∀ k, A k → ordinaryLeafMass k ≤ B) :
    ordinaryChildLaw {t : FiniteTree | t.1.numLeaves + M = n ∧ A t.1.numLeaves} ≤ B := by
  classical
  by_cases h : ∃ k, k+M=n ∧ A k
  · obtain ⟨k,hk,hA⟩ := h
    have he : {t : FiniteTree | t.1.numLeaves + M = n ∧ A t.1.numLeaves} =
        {t : FiniteTree | t.1.numLeaves = k} := by
      ext t
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨ht,_⟩
        omega
      · intro ht
        rw [ht]
        exact ⟨hk,hA⟩
    rw [he]
    exact hB k hA
  · have he : {t : FiniteTree | t.1.numLeaves + M = n ∧ A t.1.numLeaves} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      intro ht
      exact h ⟨t.1.numLeaves,ht⟩
    rw [he,measure_empty]
    exact bot_le

def portSizeTest (n : ℕ) (d : RootDecoration) (A : ℕ → Prop) (I : BlackPort d.1) :
    Set (FiniteChildren d.1) :=
  {c | forestLeafCount ⟨d.1,(d.2,c)⟩ = n ∧ A (c I).1.numLeaves}

def splitSizeTest (n : ℕ) (d : RootDecoration) (A : ℕ → Prop) (I : BlackPort d.1) :
    Set (FiniteTree × OtherChildren d.1 I) :=
  {q | q.1.1.numLeaves + completeSideMass (otherDecoration d I q.2) = n ∧ A q.1.1.numLeaves}

theorem measurableSet_splitSizeTest (n : ℕ) (d : RootDecoration) (A : ℕ → Prop) (I : BlackPort d.1) :
    MeasurableSet (splitSizeTest n d A I) := by
  have ht : Measurable (fun q : FiniteTree × OtherChildren d.1 I => q.1.1.numLeaves) :=
    measurable_nonrootLeaves.comp measurable_fst
  have hM : Measurable (fun q : FiniteTree × OtherChildren d.1 I =>
      completeSideMass (otherDecoration d I q.2)) :=
    measurable_completeSideMass.comp ((measurable_otherDecoration d I).comp measurable_snd)
  exact ((ht.add hM) (measurableSet_singleton n)).inter
    (ht ((Set.to_countable {k : ℕ | A k}).measurableSet))

theorem splitSizeTest_preimage (n : ℕ) (d : RootDecoration) (A : ℕ → Prop) (I : BlackPort d.1) :
    (childrenSplit d.1 I) ⁻¹' splitSizeTest n d A I = portSizeTest n d A I := by
  ext c
  have h := forestLeafCount_split (⟨d.1,(d.2,c)⟩ : FiniteForestSeed) I
  change ((c I).1.numLeaves + completeSideMass (completeForPort d.1 I (d.2,c)) = n ∧
    A (c I).1.numLeaves) ↔ (forestLeafCount ⟨d.1,(d.2,c)⟩ = n ∧ A (c I).1.numLeaves)
  rw [h]

theorem portSizeTest_bound [IsProbabilityMeasure ordinaryChildLaw]
    (n : ℕ) (d : RootDecoration) (A : ℕ → Prop) (I : BlackPort d.1) (B : ℝ≥0∞)
    (hB : ∀ k, A k → ordinaryLeafMass k ≤ B) :
    (Measure.pi (fun _ : BlackPort d.1 => ordinaryChildLaw)) (portSizeTest n d A I) ≤ B := by
  rw [← splitSizeTest_preimage,
    ← Measure.map_apply (childrenSplit d.1 I).measurable (measurableSet_splitSizeTest n d A I),
    (childrenSplit_measurePreserving d.1 I).map_eq,
    Measure.prod_apply_symm (measurableSet_splitSizeTest n d A I)]
  calc
    _ ≤ ∫⁻ _ : OtherChildren d.1 I, B ∂(Measure.pi (fun _ : OtherPort d.1 I => ordinaryChildLaw)) := by
      apply lintegral_mono
      intro c
      exact ordinary_slice_bound n (completeSideMass (otherDecoration d I c)) A B hB
    _ = B := by rw [lintegral_const,measure_univ,mul_one]

end WP.V5.Brownian.BC.RootEnvelope
