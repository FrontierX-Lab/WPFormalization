import Papers.WP.Proof.Local.WeilPetersson.RawFricke.BoundaryFrontierBorel
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.FiniteTypeCore

/-! On the original fixed zero pattern, every mixed admissibility condition
except the geometric marking is cut out by the actual Borel tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Topology

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.CoreCover WP.V5.Local.BasedCarrier

variable {R : CofiniteSurfaceGroup} {n : ℕ}
  (P : PeripheralSystem R.val n) (Z : Set (Fin n))

private def peripheralPowersOnFace (b : Deck R.val) : Prop :=
  ∃ (i : Fin n) (c : Deck R.val) (m : ℤ), i ∈ Z ∧ m ≠ 0 ∧
    b = c * (P.generator i) ^ m * c⁻¹

private theorem length_eq_zero_iff_mem_face (L : LengthFace n Z) (i : Fin n) :
    L.val i = 0 ↔ i ∈ Z := by
  constructor
  · intro h
    by_contra hNot
    exact (ne_of_gt ((L.property i).2 hNot)) h
  · exact (L.property i).1

private theorem positive_length_iff_not_mem_face (L : LengthFace n Z) (i : Fin n) :
    0 < L.val i ↔ i ∉ Z := by
  constructor
  · intro h hi
    exact h.ne' ((L.property i).1 hi)
  · exact (L.property i).2

/-- The unaltered reference homomorphism and length conditions, retaining all
original physical boundary axes and the two-sided cusp catalogue. -/
def actualMixedBorelConstraints : Set (LengthFace n Z × Representation R) :=
  {x | Function.Injective x.2.hom ∧ DiscreteTopology x.2.hom.range ∧
    (∀ b : Deck R.val, IsParabolicPSL (x.2.hom b) ↔ peripheralPowersOnFace P Z b) ∧
    ∀ i : Fin n, i ∉ Z →
      (IsAxial (x.2.hom (P.generator i)) ∧
        axisSet (x.2.hom (P.generator i)) ⊆ frontier (coreDomain x.2.hom.range)) ∧
      physicalLength (x.2.hom (P.generator i)) = x.1.val i}

private theorem measurableSet_face_cusps :
    MeasurableSet {r : Representation R | ∀ b : Deck R.val,
      IsParabolicPSL (r.hom b) ↔ peripheralPowersOnFace P Z b} := by
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro b
  have hB : MeasurableSet {r : Representation R | IsParabolicPSL (r.hom b)} :=
    measurableSet_isParabolicPSL.preimage (continuous_representation_evaluation R b).measurable
  by_cases h : peripheralPowersOnFace P Z b
  · simpa only [h, iff_true] using hB
  · simp only [h, iff_false]
    exact hB.compl

private theorem measurableSet_face_boundaries :
    MeasurableSet {x : LengthFace n Z × Representation R | ∀ i : Fin n, i ∉ Z →
      (IsAxial (x.2.hom (P.generator i)) ∧
        axisSet (x.2.hom (P.generator i)) ⊆ frontier (coreDomain x.2.hom.range)) ∧
      physicalLength (x.2.hom (P.generator i)) = x.1.val i} := by
  rw [show {x : LengthFace n Z × Representation R | ∀ i : Fin n, i ∉ Z →
      (IsAxial (x.2.hom (P.generator i)) ∧
        axisSet (x.2.hom (P.generator i)) ⊆ frontier (coreDomain x.2.hom.range)) ∧
      physicalLength (x.2.hom (P.generator i)) = x.1.val i} =
      ⋂ i : Fin n, {x | i ∉ Z →
      (IsAxial (x.2.hom (P.generator i)) ∧
        axisSet (x.2.hom (P.generator i)) ⊆ frontier (coreDomain x.2.hom.range)) ∧
      physicalLength (x.2.hom (P.generator i)) = x.1.val i} by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]]
  apply MeasurableSet.iInter
  intro i
  by_cases h : i ∈ Z
  · simp [h]
  · simp only [h, not_false_eq_true, true_implies]
    have hRead : Measurable (fun x : LengthFace n Z × Representation R =>
        physicalLength (x.2.hom (P.generator i))) :=
      measurable_original_physicalLength.comp
        ((continuous_representation_evaluation R (P.generator i)).measurable.comp measurable_snd)
    have hLen : Measurable (fun x : LengthFace n Z × Representation R => x.1.val i) :=
      (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst)
    exact ((measurableSet_actual_axial_frontier (P.generator i)).preimage measurable_snd).inter
      (measurableSet_eq_fun hRead hLen)

/-- The actual positive boundary, cusp, discreteness and faithfulness tests
are all Borel on the original length and representation product. -/
theorem measurableSet_actualMixedBorelConstraints :
    MeasurableSet (actualMixedBorelConstraints P Z) :=
  ((measurableSet_faithful_representation R).preimage measurable_snd).inter
    (((measurableSet_discrete_representation_image R).preimage measurable_snd).inter
      (((measurableSet_face_cusps P Z).preimage measurable_snd).inter
        (measurableSet_face_boundaries P Z)))

/-- The only further condition in the original raw locus is existence of the
genuine orientation-compatible marking lift. -/
theorem mixedAdmissible_iff_actualMixedBorelConstraints_and_marking
    (x : LengthFace n Z × Representation R) :
    MixedAdmissible P x.1.val x.2 ↔
      x ∈ actualMixedBorelConstraints P Z ∧ HasGeometricMarking R x.2 := by
  constructor
  · intro h
    refine ⟨⟨h.faithful, h.discrete, ?_, ?_⟩, h.marking⟩
    · intro b
      simpa only [length_eq_zero_iff_mem_face, peripheralPowersOnFace] using h.cusps b
    · intro i hi
      have hP := (positive_length_iff_not_mem_face Z x.1 i).2 hi
      exact ⟨⟨h.boundary_axial i hP, h.boundary_frontier i hP⟩, h.boundary_length i hP⟩
  · rintro ⟨⟨hf, hd, hc, hb⟩, hm⟩
    have hCore := faithful_discrete_representation_core x.2 hf hd
    refine ⟨x.1.nonnegative, hf, hd, faithful_representation_range_torsionFree x.2 hf, hm,
      ?_, ?_, ?_, ?_, hCore.1, hCore.2⟩
    · intro b
      simpa only [length_eq_zero_iff_mem_face, peripheralPowersOnFace] using hc b
    · intro i hi
      exact (hb i ((positive_length_iff_not_mem_face Z x.1 i).1 hi)).1.1
    · intro i hi
      exact (hb i ((positive_length_iff_not_mem_face Z x.1 i).1 hi)).2
    · intro i hi
      exact (hb i ((positive_length_iff_not_mem_face Z x.1 i).1 hi)).1.2

#print axioms measurableSet_actualMixedBorelConstraints
#print axioms mixedAdmissible_iff_actualMixedBorelConstraints_and_marking

end WP.V5.Local.BorderedSource
