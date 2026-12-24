import Papers.WP.Proof.Local.BorderedSource.ReferenceOrbitCount
import Papers.WP.Proof.Local.ActualSupportFunctor.RegularityBorel

/-! The genuine reference orbit statistic on the entire positive boundary
face, with Borel dependence on the inherited length as well as the child. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource (GeometricMarkingGroup)
open WP.V5.ActualCutFibres WP.V5.ActualSupportRegularity

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  (M : GeometricMarkingGroup P) (b : Deck R.val)
  {Z : Set (Fin n)}

private def totalReferenceWordLength (ρ : TotalRepresentation P Z)
    (w : ReferenceUnorientedWord R) : ℝ :=
  referenceWordLength (P := P) (L := ρ.val.1.val) ⟨ρ.val.2,ρ.property⟩ w

/-- The same geometric unoriented orbit is counted on every actual slice
of this one varying-length face. -/
def totalReferenceOrbitLengthTest (F : ℝ → ℝ≥0∞) : TotalModuli P Z → ℝ≥0∞ :=
  Quot.lift (fun ρ : TotalRepresentation P Z =>
    referenceOrbitLengthTest M b F (BorderedWP.toModuli ⟨ρ.val.2,ρ.property⟩)) (by
    rintro ⟨⟨L,ρ⟩,hρ⟩ ⟨⟨L',τ⟩,hτ⟩ ⟨hLen,hMark⟩
    change L = L' at hLen
    subst L'
    exact congrArg (referenceOrbitLengthTest (L := L.val) M b F) (Quot.sound hMark))

@[simp] theorem totalReferenceOrbitLengthTest_moduliSlice (L : LengthFace n Z)
    (F : ℝ → ℝ≥0∞) (X : BorderedWP.Moduli P L.val) :
    totalReferenceOrbitLengthTest M b F (moduliSlice P L X) =
      referenceOrbitLengthTest M b F X := by
  induction X using Quot.inductionOn with
  | h ρ => rfl

attribute [local instance] totalRepresentationMeasurable totalRepresentationBorel

private theorem measurable_totalReferenceWordLength (w : ReferenceUnorientedWord R) :
    Measurable (fun ρ : TotalRepresentation P Z => totalReferenceWordLength ρ w) := by
  induction w using Quot.ind with
  | _ d =>
    change Measurable (fun ρ : TotalRepresentation P Z => physicalLength (ρ.val.2.hom d))
    apply measurable_of_Iio
    intro c
    have hEq :
        (fun ρ : TotalRepresentation P Z => physicalLength (ρ.val.2.hom d)) ⁻¹' Iio c =
          ⋃ z : ℍ, {ρ : TotalRepresentation P Z | dist z (ρ.val.2.hom d • z) < c} := by
      ext ρ
      change physicalLength (ρ.val.2.hom d) < c ↔ _
      have hBelow : BddBelow (range (fun z : ℍ => dist z (ρ.val.2.hom d • z))) :=
        ⟨0,fun _ ⟨_,hz⟩ => hz ▸ dist_nonneg⟩
      rw [physicalLength,csInf_lt_iff hBelow ⟨_,mem_range_self UpperHalfPlane.I⟩]
      constructor
      · rintro ⟨_,⟨z,rfl⟩,hz⟩
        exact mem_iUnion.mpr ⟨z,hz⟩
      · intro h
        obtain ⟨z,hz⟩ := mem_iUnion.mp h
        exact ⟨_,mem_range_self z,hz⟩
    rw [hEq]
    apply IsOpen.measurableSet
    apply isOpen_iUnion
    intro z
    have hEval : Continuous (fun ρ : Representation R => ρ.hom d) :=
      (continuous_apply d).comp continuous_induced_dom
    exact isOpen_lt (continuous_const.dist
      ((hEval.comp (continuous_snd.comp continuous_subtype_val)).smul continuous_const)) continuous_const

/-- Joint Borel measurability of the orbit weight on the actual full face.
Only the previously registered Borel quotient identification is used. -/
theorem measurable_totalReferenceOrbitLengthTest (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    Measurable (totalReferenceOrbitLengthTest (Z := Z) M b F) := by
  have hQ := totalQuotientBorel_of_classical P Z
  change MeasurableSpace.map (fun ρ : TotalRepresentation P Z =>
    (Quot.mk _ ρ : TotalModuli P Z)) _ = _ at hQ
  change @Measurable (TotalModuli P Z) ℝ≥0∞ (borel (TotalModuli P Z))
    inferInstance (totalReferenceOrbitLengthTest M b F)
  rw [←hQ]
  change Measurable (fun ρ : TotalRepresentation P Z =>
    ∑' w : ReferenceWordOrbit M b, F (totalReferenceWordLength ρ w.val))
  letI : Countable (Deck R.val) := inferInstance
  letI : Countable (ReferenceUnorientedWord R) :=
    (show Function.Surjective (referenceUnorientedWord (R := R)) from Quot.mk_surjective).countable
  letI : Countable (ReferenceWordOrbit M b) := inferInstanceAs (Countable (Set.range _))
  exact Measurable.tsum (fun w => hF.comp (measurable_totalReferenceWordLength w.val))

end WP.V5.Local.BorderedSource
