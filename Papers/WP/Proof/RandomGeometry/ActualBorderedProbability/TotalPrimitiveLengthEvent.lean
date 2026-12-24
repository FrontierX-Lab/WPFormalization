import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.PrimitiveLengthProcess
import Papers.WP.Proof.Local.BorderedSource.TotalFaces

/-! Physical primitive length events on the genuine varying-length
holonomy quotient, with its original fixed zero-pattern face topology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

/-- A finite tuple of open physical windows is tested on the same actual
unmarked point as its boundary lengths vary in the face. -/
def totalActualPrimitiveLengthEvent {k : ℕ} (I : Fin k → Set ℝ) : Set (TotalModuli P Z) :=
  Quot.lift (fun ρ : TotalRepresentation P Z =>
    MarkedPrimitiveLengthTuple (⟨ρ.val.2, ρ.property⟩ : MarkedRepresentation P ρ.val.1.val) I)
    (by
      rintro ⟨⟨L, ρ⟩, hρ⟩ ⟨⟨K, σ⟩, hσ⟩ ⟨hL, hOrbit⟩
      change L = K at hL
      subst K
      let a : MarkedRepresentation P L.val := ⟨ρ, hρ⟩
      let b : MarkedRepresentation P L.val := ⟨σ, hσ⟩
      exact congrArg (fun x => x ∈ actualPrimitiveLengthEvent P L.val I)
        (show toModuli a = toModuli b from Quot.sound hOrbit))

theorem isOpen_totalActualPrimitiveLengthEvent {k : ℕ} (I : Fin k → Set ℝ)
    (hI : ∀ i, IsOpen (I i)) : IsOpen (totalActualPrimitiveLengthEvent P Z I) := by
  apply isQuotientMap_quot_mk.isOpen_preimage.mp
  let A := {a : Fin k → Deck R.val // (∀ i, IsPrimitiveDeck R.val (a i)) ∧
    ∀ i j, i ≠ j → ¬ PrimitiveLengthConjugateOrInverse (a i) (a j)}
  have hSet : (Quot.mk (@TotalMarkingOrbit R n P Z)) ⁻¹' totalActualPrimitiveLengthEvent P Z I =
      ⋃ a : A, ⋂ i : Fin k, {ρ : TotalRepresentation P Z |
        IsAxial (ρ.val.2.hom (a.val i)) ∧ pslWaistLength (ρ.val.2.hom (a.val i)) ∈ I i} := by
    ext ρ
    change MarkedPrimitiveLengthTuple
      (⟨ρ.val.2, ρ.property⟩ : MarkedRepresentation P ρ.val.1.val) I ↔ _
    constructor
    · rintro ⟨a, hp, hd, hLen⟩
      exact mem_iUnion.mpr ⟨⟨a, hp, hd⟩, mem_iInter.mpr hLen⟩
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.mp h
      exact ⟨a.val, a.property.1, a.property.2, mem_iInter.mp ha⟩
  rw [hSet]
  apply isOpen_iUnion
  intro a
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_axial_waist_length_window (I i) (hI i)).preimage
    ((continuous_holonomy_eval (a.val i)).comp (continuous_snd.comp continuous_subtype_val))

theorem preimage_totalActualPrimitiveLengthEvent_moduliSlice {k : ℕ} (I : Fin k → Set ℝ)
    (L : LengthFace n Z) :
    moduliSlice P L ⁻¹' totalActualPrimitiveLengthEvent P Z I =
      actualPrimitiveLengthEvent P L.val I := by
  ext x
  induction x using Quot.ind with
  | _ ρ => rfl

end WP.V5.Local.BorderedSource
