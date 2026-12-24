import Papers.WP.Proof.Geometry.FiniteSideMatchingPresentation
import Vendor.SurfaceClassification.NormalForm

/-!
The constructed one-face word realizes exactly the closed disk with its original involutive
side reversals. The comparison is proved on side generators in both directions.
-/

noncomputable section

namespace WP.Topology.PartialMatchingClassification.FiniteSideMatching

open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex

variable {n : ℕ} (M : FiniteSideMatching n)

abbrev typedComplex : SurfaceCellComplex := oneFacePresentation M.Edge M.word

/-- Every original side remains a separate boundary occurrence of the same one face. -/
def occurrence : Fin n ≃ M.typedComplex.BoundaryOccurrence where
  toFun i := ⟨PUnit.unit, Fin.cast M.word_length.symm i⟩
  invFun o := Fin.cast M.word_length o.2
  left_inv i := Fin.ext rfl
  right_inv := by
    rintro ⟨f, i⟩
    cases f
    apply Sigma.ext rfl
    exact heq_of_eq (Fin.ext rfl)

@[simp]
theorem occurrence_dart (i : Fin n) :
    M.typedComplex.occurrenceDart (M.occurrence i) = M.dart i := by
  change M.word.get (Fin.cast M.word_length.symm i) = M.dart i
  simp only [word, List.get_ofFn]
  congr 1

/-- The actual one-face coproduct is the same complex closed unit disk. -/
def carrierHomeomorph : M.typedComplex.PolygonalPreRealization ≃ₜ Complex.ClosedUnitDisc :=
  PolygonGluing.oneFacePreRealizationHomeomorph M.word.length

/-- The original cyclic arc, with the original uniform angular parameter. -/
def arc (_M : FiniteSideMatching n) (i : Fin n) (t : unitInterval) :
    Complex.ClosedUnitDisc :=
  Complex.ClosedUnitDisc.bdyPtOfReal (((i.val : ℝ) + t) / n)

theorem carrierHomeomorph_side (i : Fin n) (t : unitInterval) :
    M.carrierHomeomorph ((M.typedComplex.occurrenceSide (M.occurrence i)).point t) =
      M.arc i t := by
  change (PolygonGluing.oneFacePreRealizationHomeomorph M.word.length)
    ((⟨PUnit.unit, Fin.cast M.word_length.symm i⟩ :
      PolygonGluing.Side PUnit.{1} (fun _ => M.word.length)).point t) = M.arc i t
  simpa only [word_length, Fin.val_cast, arc] using
    (PolygonGluing.oneFacePreRealizationHomeomorph_sidePoint
      (Fin.cast M.word_length.symm i) t)

/-- Only two-element side orbits are identified; fixed physical sides are not folded. -/
def relation (x y : Complex.ClosedUnitDisc) : Prop :=
  ∃ i, M.mate i ≠ i ∧ ∃ t : unitInterval,
    x = M.arc i t ∧ y = M.arc (M.mate i) (unitInterval.symm t)

theorem occurrence_not_boundary (i : Fin n) (hi : M.mate i ≠ i) :
    ¬M.typedComplex.IsBoundaryDart (M.typedComplex.occurrenceDart (M.occurrence i)) := by
  rintro ⟨o, _ho, hu⟩
  have hself : M.typedComplex.Occurs
      (M.typedComplex.occurrenceDart (M.occurrence i)) (M.occurrence i) := Or.inl rfl
  have hmate : M.typedComplex.Occurs
      (M.typedComplex.occurrenceDart (M.occurrence i)) (M.occurrence (M.mate i)) := by
    apply Or.inr
    change M.typedComplex.occurrenceDart (M.occurrence (M.mate i)) =
      SignedDart.flip (M.typedComplex.occurrenceDart (M.occurrence i))
    rw [occurrence_dart, occurrence_dart]
    exact M.dart_mate i hi
  exact hi (M.occurrence.injective ((hu _ hmate).trans (hu _ hself).symm))

/-- Each original seam is an actual compatible pairing of two distinct boundary positions. -/
def seamPairing (i : Fin n) (hi : M.mate i ≠ i) : M.typedComplex.BoundaryPairing where
  source := M.occurrence i
  target := M.occurrence (M.mate i)
  source_ne_target := fun h => hi (M.occurrence.injective h).symm
  source_not_boundary := M.occurrence_not_boundary i hi
  target_not_boundary := M.occurrence_not_boundary (M.mate i) (by
    rw [M.involutive i]
    exact Ne.symm hi)
  direction := .opposite
  compatible := by
    change M.typedComplex.occurrenceDart (M.occurrence (M.mate i)) =
      SignedDart.flip (M.typedComplex.occurrenceDart (M.occurrence i))
    rw [occurrence_dart, occurrence_dart]
    exact M.dart_mate i hi

/-- Every compatible library pairing is exactly one of the original reversed seams. -/
theorem pairing_spec (p : M.typedComplex.BoundaryPairing) :
    ∃ i, M.mate i ≠ i ∧ p.source = M.occurrence i ∧
      p.target = M.occurrence (M.mate i) ∧ p.direction = .opposite := by
  obtain ⟨i, hi⟩ := M.occurrence.surjective p.source
  obtain ⟨j, hj⟩ := M.occurrence.surjective p.target
  have hne : i ≠ j := by
    intro h
    exact p.source_ne_target (hi.symm.trans ((congrArg M.occurrence h).trans hj))
  cases hd : p.direction with
  | same =>
      have hcompat : M.dart j = M.dart i := by
        have h := p.compatible
        rw [hd, ← hi, ← hj] at h
        change M.typedComplex.occurrenceDart (M.occurrence j) =
          M.typedComplex.occurrenceDart (M.occurrence i) at h
        rw [occurrence_dart, occurrence_dart] at h
        exact h
      exact False.elim (hne (M.dart_injective hcompat).symm)
  | opposite =>
      have hcompat : M.dart j = SignedDart.flip (M.dart i) := by
        have h := p.compatible
        rw [hd, ← hi, ← hj] at h
        change M.typedComplex.occurrenceDart (M.occurrence j) =
          SignedDart.flip (M.typedComplex.occurrenceDart (M.occurrence i)) at h
        rw [occurrence_dart, occurrence_dart] at h
        exact h
      obtain ⟨hji, hfix⟩ := (M.dart_eq_flip_iff i j).mp hcompat
      exact ⟨i, hfix, hi.symm, hj.symm.trans (congrArg M.occurrence hji), rfl⟩

theorem generator_to_relation (hn : 0 < n)
    (x y : M.typedComplex.PolygonalPreRealization)
    (h : PolygonGluing.Generator
      (M.typedComplex.polygonalIdentifications (M.typed_presentation_valid hn)) x y) :
    Relation.EqvGen M.relation (M.carrierHomeomorph x) (M.carrierHomeomorph y) := by
  cases h with
  | glue identification hmem t =>
      obtain ⟨p, rfl⟩ := hmem
      obtain ⟨i, hi, hs, ht, hd⟩ := M.pairing_spec p
      apply Relation.EqvGen.rel
      refine ⟨i, hi, t, ?_, ?_⟩
      · change M.carrierHomeomorph ((M.typedComplex.occurrenceSide p.source).point t) = _
        rw [hs, M.carrierHomeomorph_side]
      · change M.carrierHomeomorph ((M.typedComplex.occurrenceSide p.target).point
          (p.direction.homeomorph t)) = _
        rw [ht, hd, PolygonGluing.ParameterDirection.homeomorph_opposite_apply,
          M.carrierHomeomorph_side]

theorem relation_to_generator (hn : 0 < n) (x y : Complex.ClosedUnitDisc)
    (h : M.relation x y) :
    Relation.EqvGen (PolygonGluing.Generator
      (M.typedComplex.polygonalIdentifications (M.typed_presentation_valid hn)))
      (M.carrierHomeomorph.symm x) (M.carrierHomeomorph.symm y) := by
  obtain ⟨i, hi, t, rfl, rfl⟩ := h
  rw [← M.carrierHomeomorph_side i t,
    ← M.carrierHomeomorph_side (M.mate i) (unitInterval.symm t),
    M.carrierHomeomorph.symm_apply_apply, M.carrierHomeomorph.symm_apply_apply]
  exact Relation.EqvGen.rel _ _
    (.glue (M.seamPairing i hi).identification
      (pairing_identification_mem (M.typed_presentation_valid hn) (M.seamPairing i hi)) t)

/-- Exact realization of the independently defined paired standard disk. -/
def typedRealizationHomeomorph (hn : 0 < n) :
    M.typedComplex.PolygonalRealization (M.typed_presentation_valid hn) ≃ₜ Quot M.relation :=
  eqvGenQuotientCongrRawOfGeneratorMaps M.carrierHomeomorph
    (M.generator_to_relation hn) (M.relation_to_generator hn)

theorem typedRealizationHomeomorph_mk (hn : 0 < n)
    (x : M.typedComplex.PolygonalPreRealization) :
    M.typedRealizationHomeomorph hn
      (M.typedComplex.polygonalMk (M.typed_presentation_valid hn) x) =
        Quot.mk M.relation (M.carrierHomeomorph x) := rfl

/-- The finite-cyclic enumeration changes neither the disk nor its side relation. -/
def presentationRealizationHomeomorph (hn : 0 < n) :
    M.presentation.PolygonalRealization (M.presentation_valid hn) ≃ₜ Quot M.relation :=
  (FiniteCyclicPresentation.ofOneFaceWordRealizationHomeomorph M.word
    (M.presentation_valid hn) (M.typed_presentation_valid hn)).trans
      (M.typedRealizationHomeomorph hn)

theorem presentationRealizationHomeomorph_mk (hn : 0 < n)
    (x : M.presentation.PolygonalPreRealization) :
    M.presentationRealizationHomeomorph hn
      (M.presentation.polygonalMk (M.presentation_valid hn) x) =
        Quot.mk M.relation (M.carrierHomeomorph
          (FiniteCyclicPresentation.ofOneFaceWordPreHomeomorph M.word x)) := rfl

/-- The normal form is produced from the actual finite word, not supplied as an input. -/
def normalization (hn : 0 < n) :
    FiniteCyclicPresentation.NormalizationResult ⟨M.presentation, M.presentation_valid hn⟩ :=
  FiniteCyclicPresentation.normalizeConnectedToCanonical
    ⟨M.presentation, M.presentation_valid hn⟩ M.presentation_connected

/-- The genuine paired disk has the exact three canonical quotient representatives. -/
theorem hasEvalRepresentative (hn : 0 < n) :
    Nonempty (Quot M.relation ≃ₜ SphereRepresentative) ∨
      ∃ p b,
        ((1 ≤ p ∨ 1 ≤ b) ∧ Nonempty (Quot M.relation ≃ₜ Quot (OrientableRel p b))) ∨
          (1 ≤ p ∧ Nonempty (Quot M.relation ≃ₜ Quot (NonOrientableRel p b))) := by
  let E := (M.presentationRealizationHomeomorph hn).symm
  rcases M.presentation.hasEvalRepresentative (M.presentation_valid hn)
      M.presentation_connected with hs | ⟨p, b, ho | hno⟩
  · exact Or.inl (hs.map fun e => E.trans e)
  · exact Or.inr ⟨p, b, Or.inl ⟨ho.1, ho.2.map fun e => E.trans e⟩⟩
  · exact Or.inr ⟨p, b, Or.inr ⟨hno.1, hno.2.map fun e => E.trans e⟩⟩

end WP.Topology.PartialMatchingClassification.FiniteSideMatching
