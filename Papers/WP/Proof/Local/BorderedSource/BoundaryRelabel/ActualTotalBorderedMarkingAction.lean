import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorderedMarkingAction
import Papers.WP.Proof.Local.BorderedSource.FrickeExhaustion
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.TotalOrbitTopology
import Papers.WP.Proof.Spectral.Huang.PantsConjugacy.MarkedConjugacy

/-! The original geometric marking group acts on the whole physical
fixed-zero-pattern face by the same inverse precomposition on every slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Spectral.PantsConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (M : GeometricMarkingGroup P)

private theorem totalMappingClassOf_surjective : Function.Surjective (mappingClassOf P M) := by
  let : M.inner.Normal := M.inner_normal
  exact QuotientGroup.mk'_surjective M.inner

private def totalGeometricRepresentative (a : MappingClass P M) : M.geometricAut :=
  (totalMappingClassOf_surjective P M a).choose

private theorem mappingClassOf_totalGeometricRepresentative (a : MappingClass P M) :
    mappingClassOf P M (totalGeometricRepresentative P M a) = a :=
  (totalMappingClassOf_surjective P M a).choose_spec

/-- Represented length and the whole marked holonomy after literal inverse
precomposition by an actual geometric deck automorphism. -/
def totalPrecomposeMarked (a : M.geometricAut)
    (ρ : TotalRepresentation P Z) : TotalRepresentation P Z := by
  let L := ρ.val.1
  let v : BorderedWP.MarkedRepresentation P L.val := ⟨ρ.val.2, ρ.property⟩
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L.val M
  exact ⟨(L, BorderedWP.precompose P L.val a v), C.admissible a v⟩

private theorem totalPrecomposeMarked_conjugate (a : M.geometricAut)
    {ρ σ : TotalRepresentation P Z} (h : TotalConjugate ρ σ) :
    TotalConjugate (totalPrecomposeMarked P Z M a ρ) (totalPrecomposeMarked P Z M a σ) := by
  obtain ⟨hL, c, hc⟩ := h
  exact ⟨hL, c, fun d => hc (a.val.symm d)⟩

private theorem continuous_totalPrecomposeMarked (a : M.geometricAut) :
    Continuous (totalPrecomposeMarked P Z M a) := by
  have hRep : Continuous (fun ρ : TotalRepresentation P Z =>
      (totalPrecomposeMarked P Z M a ρ).val.2) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro d
    exact (continuous_representation_evaluation R (a.val.symm d)).comp
      (continuous_snd.comp continuous_subtype_val)
  exact ((continuous_fst.comp continuous_subtype_val).prodMk hRep).subtype_mk _

/-- The motion on the total marked quotient uses the literal inverse
precomposition of the original deck-word evaluation. -/
def actualTotalMarkedMove (a : MappingClass P M) : TotalMarkedClass P Z → TotalMarkedClass P Z :=
  Quot.map (totalPrecomposeMarked P Z M (totalGeometricRepresentative P M a))
    (fun _ _ h => totalPrecomposeMarked_conjugate P Z M _ h)

theorem continuous_actualTotalMarkedMove (a : MappingClass P M) :
    Continuous (actualTotalMarkedMove P Z M a) :=
  continuous_quot_map _ (continuous_totalPrecomposeMarked P Z M _)

/-- On each fixed slice the whole-face action is exactly the existing
literal mapping-class action, for any supplied inverse-precomposition proof. -/
theorem actualTotalMarkedMove_markedSlice (L : LengthFace n Z)
    (C : BorderedWP.InversePrecompositionAction P L.val M) (a : MappingClass P M)
    (x : BorderedWP.MarkedClass P L.val) :
    actualTotalMarkedMove P Z M a (markedSlice P L x) =
      markedSlice P L (BorderedWP.move P L.val C a x) := by
  induction x using Quot.ind with
  | _ ρ =>
    let A := totalGeometricRepresentative P M a
    have hRep := C.on_representatives A ρ
    rw [show mappingClassOf P M A = a from mappingClassOf_totalGeometricRepresentative P M a]
      at hRep
    exact (congrArg (markedSlice P L) hRep).symm

theorem totalMarkedClass_exists_slice (y : TotalMarkedClass P Z) :
    ∃ (L : LengthFace n Z) (x : BorderedWP.MarkedClass P L.val), markedSlice P L x = y := by
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep y
  let v : BorderedWP.MarkedRepresentation P ρ.val.1.val := ⟨ρ.val.2, ρ.property⟩
  exact ⟨ρ.val.1, BorderedWP.toMarkedClass v, rfl⟩

/-- Equality of total marked representatives keeps the length parameter
and a single real PSL conjugator. -/
theorem totalMarkedClass_rep_eq_iff (ρ σ : TotalRepresentation P Z) :
    (Quot.mk (@TotalConjugate R n P Z) ρ : TotalMarkedClass P Z) = Quot.mk _ σ ↔
      TotalConjugate ρ σ := by
  have hConj := representationConjugate_equivalence R
  have hRel : Equivalence (@TotalConjugate R n P Z) :=
    ⟨fun a => ⟨rfl, hConj.refl a.val.2⟩,
      fun ⟨hL, h⟩ => ⟨hL.symm, hConj.symm h⟩,
      fun ⟨hL, h⟩ ⟨hK, k⟩ => ⟨hL.trans hK, hConj.trans h k⟩⟩
  exact ⟨fun h => hRel.eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

theorem actualTotalMarkedMove_on_representatives (a : M.geometricAut)
    (ρ : TotalRepresentation P Z) :
    actualTotalMarkedMove P Z M (mappingClassOf P M a) (Quot.mk _ ρ) =
      Quot.mk _ (totalPrecomposeMarked P Z M a ρ) := by
  let L := ρ.val.1
  let v : BorderedWP.MarkedRepresentation P L.val := ⟨ρ.val.2, ρ.property⟩
  let C := BorderedWP.actualBorderedInversePrecompositionAction P L.val M
  let v' : BorderedWP.MarkedRepresentation P L.val :=
    ⟨BorderedWP.precompose P L.val a v, C.admissible a v⟩
  change actualTotalMarkedMove P Z M (mappingClassOf P M a)
      (markedSlice P L (BorderedWP.toMarkedClass v)) =
    markedSlice P L (BorderedWP.toMarkedClass v')
  rw [actualTotalMarkedMove_markedSlice P Z M L C]
  exact congrArg (markedSlice P L) (C.on_representatives a v)

/-- Group laws follow on the full varying-length space from the same
group laws of its fixed-length restrictions. -/
@[instance_reducible]
def actualTotalMarkedAction : MulAction (MappingClass P M) (TotalMarkedClass P Z) where
  smul := actualTotalMarkedMove P Z M
  one_smul y := by
    obtain ⟨L, x, rfl⟩ := totalMarkedClass_exists_slice P Z y
    let C := BorderedWP.actualBorderedInversePrecompositionAction P L.val M
    let : MulAction (MappingClass P M) (BorderedWP.MarkedClass P L.val) := C.action
    change actualTotalMarkedMove P Z M 1 (markedSlice P L x) = markedSlice P L x
    rw [actualTotalMarkedMove_markedSlice P Z M L C]
    exact congrArg (markedSlice P L) (one_smul (MappingClass P M) x)
  mul_smul a b y := by
    obtain ⟨L, x, rfl⟩ := totalMarkedClass_exists_slice P Z y
    let C := BorderedWP.actualBorderedInversePrecompositionAction P L.val M
    let : MulAction (MappingClass P M) (BorderedWP.MarkedClass P L.val) := C.action
    change actualTotalMarkedMove P Z M (a * b) (markedSlice P L x) =
      actualTotalMarkedMove P Z M a (actualTotalMarkedMove P Z M b (markedSlice P L x))
    simp only [actualTotalMarkedMove_markedSlice P Z M L C]
    exact congrArg (markedSlice P L) (mul_smul a b x)

/-- External lengths are the literal parameter of the holonomy point. -/
def totalMarkedLength : TotalMarkedClass P Z → LengthFace n Z :=
  Quot.lift (fun ρ : TotalRepresentation P Z => ρ.val.1) (fun _ _ h => h.1)

theorem totalMarkedLength_actualTotalMarkedMove (a : MappingClass P M) (x : TotalMarkedClass P Z) :
    totalMarkedLength P Z (actualTotalMarkedMove P Z M a x) = totalMarkedLength P Z x :=
  Quot.inductionOn x (fun _ => rfl)

end WP.V5.Local.BorderedSource
