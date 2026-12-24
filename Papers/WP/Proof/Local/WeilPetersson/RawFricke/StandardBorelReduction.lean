import Papers.WP.Proof.Local.WeilPetersson.RawFricke.MixedBorelConstraints

/-! Reduction of the standard Borel property for the original raw fixed face
to Borel measurability of its actual geometric marking locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP

/-- A fixed external zero pattern is measurable in the actual finite real
length coordinates. -/
theorem measurableSet_actual_length_face (n : ℕ) (Z : Set (Fin n)) :
    MeasurableSet {L : Fin n → ℝ | ∀ i, (i ∈ Z → L i = 0) ∧ (i ∉ Z → 0 < L i)} := by
  rw [show {L : Fin n → ℝ | ∀ i, (i ∈ Z → L i = 0) ∧ (i ∉ Z → 0 < L i)} =
      ⋂ i : Fin n, {L | (i ∈ Z → L i = 0) ∧ (i ∉ Z → 0 < L i)} by
    ext L
    simp only [mem_ofPred_eq, mem_iInter]]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ Z
  · simp only [hi, true_implies, not_true_eq_false, false_implies, and_true]
    exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  · simp only [hi, false_implies, not_false_eq_true, true_implies, true_and]
    exact measurableSet_lt measurable_const (measurable_pi_apply i)

/-- The actual product of external lengths and marked homomorphisms is
standard Borel before the geometric locus is cut out. -/
theorem actual_length_representation_standardBorel (R : CofiniteSurfaceGroup)
    (n : ℕ) (Z : Set (Fin n)) :
    StandardBorelSpace (LengthFace n Z × Representation R) := by
  let : StandardBorelSpace (LengthFace n Z) := (measurableSet_actual_length_face n Z).standardBorel
  let : PolishSpace (Representation R) := representation_polishSpace R
  infer_instance

/-- Measurability of the genuine geometric marking on the other exact loci
suffices for the standard Borel structure of the unchanged original raw face. -/
theorem actual_totalRepresentation_standardBorel_of_marking
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))
    (hMark : MeasurableSet {x : LengthFace n Z × Representation R |
      x ∈ actualMixedBorelConstraints P Z → HasGeometricMarking R x.2}) :
    @StandardBorelSpace (TotalRepresentation P Z) (borel (TotalRepresentation P Z)) := by
  let : StandardBorelSpace (LengthFace n Z × Representation R) :=
    actual_length_representation_standardBorel R n Z
  have hEq : {x : LengthFace n Z × Representation R | MixedAdmissible P x.1.val x.2} =
      actualMixedBorelConstraints P Z ∩
        {x | x ∈ actualMixedBorelConstraints P Z → HasGeometricMarking R x.2} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff,
      mixedAdmissible_iff_actualMixedBorelConstraints_and_marking]
    tauto
  have hMeas : MeasurableSet {x : LengthFace n Z × Representation R |
      MixedAdmissible P x.1.val x.2} := by
    rw [hEq]
    exact (measurableSet_actualMixedBorelConstraints P Z).inter hMark
  let K := {x : LengthFace n Z × Representation R | MixedAdmissible P x.1.val x.2}
  have hK : StandardBorelSpace K := hMeas.standardBorel
  let : PolishSpace (Representation R) := representation_polishSpace R
  have he : borel K = (inferInstance : MeasurableSpace K) :=
    (BorelSpace.measurable_eq (α := K)).symm
  change @StandardBorelSpace K (borel K)
  rw [he]
  exact hK

#print axioms actual_totalRepresentation_standardBorel_of_marking

end WP.V5.Local.BorderedSource
