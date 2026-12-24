import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.Group.Action.Hom

/-! The marked cover of an ordered unoriented multicurve uses the stabilizer
of each specified reference word, on the actual geometric mapping class group. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.FN

/-- Unoriented conjugacy classes of deck transformations. -/
def referenceWordSetoid (Γ : SurfaceGroup) : Setoid (Deck Γ) :=
  ⟨pslConjugateOrInverse, pslConjugateOrInverse_equivalence⟩

abbrev ReferenceWordClass (Γ : SurfaceGroup) := Quotient (referenceWordSetoid Γ)

/-- The unoriented word of a reference transformation. -/
def referenceWordClass {Γ : SurfaceGroup} (b : Deck Γ) : ReferenceWordClass Γ := Quotient.mk _ b

@[simp] theorem referenceWordClass_eq_iff {Γ : SurfaceGroup} (b d : Deck Γ) :
    referenceWordClass b = referenceWordClass d ↔ pslConjugateOrInverse b d := Quotient.eq

private def referenceWordPermutation {Γ : SurfaceGroup} (a : MulAut (Deck Γ)) :
    Equiv.Perm (ReferenceWordClass Γ) where
  toFun := Quotient.map a (fun _ _ ha => pslConjugateOrInverse_map a ha)
  invFun := Quotient.map a.symm (fun _ _ ha => pslConjugateOrInverse_map a.symm ha)
  left_inv x := Quotient.inductionOn x fun b => by
    change referenceWordClass (a.symm (a b)) = referenceWordClass b
    rw [a.symm_apply_apply]
  right_inv x := Quotient.inductionOn x fun b => by
    change referenceWordClass (a (a.symm b)) = referenceWordClass b
    rw [a.apply_symm_apply]

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  (M : GeometricMarkingGroup P)

private def geometricWordPermutation : M.geometricAut →* Equiv.Perm (ReferenceWordClass R.val) where
  toFun a := referenceWordPermutation a.val
  map_one' := by
    apply Equiv.ext
    intro x
    induction x using Quotient.inductionOn with
    | _ b => rfl
  map_mul' a d := by
    apply Equiv.ext
    intro x
    induction x using Quotient.inductionOn with
    | _ b => rfl

/-- Inner changes of basepoint act trivially on the unoriented words, so the
ordinary geometric re-marking descends to the actual outer group. -/
def markingWordPermutation : MappingClass P M →* Equiv.Perm (ReferenceWordClass R.val) := by
  let : M.inner.Normal := M.inner_normal
  refine QuotientGroup.lift M.inner (geometricWordPermutation M) (fun a ha => ?_)
  obtain ⟨d, hd⟩ := (M.inner_mem a).mp ha
  apply Equiv.ext
  intro x
  induction x using Quotient.inductionOn with
  | _ b =>
    change referenceWordClass (a.val b) = referenceWordClass b
    rw [hd, referenceWordClass_eq_iff]
    exact (pslConjugateOrInverse_equivalence (Γ := R.val)).symm ⟨d, Or.inl rfl⟩

instance referenceWordClassAction : MulAction (MappingClass P M) (ReferenceWordClass R.val) :=
  MulAction.compHom (ReferenceWordClass R.val) (markingWordPermutation M)

@[simp] theorem markingClassOf_referenceWordClass (a : M.geometricAut) (d : Deck R.val) :
    mappingClassOf P M a • referenceWordClass d = referenceWordClass (a.val d) := rfl

/-- The stabilizer fixes each of the prescribed ordered physical slots. -/
def referenceOrderedTupleStabilizer {r : ℕ} (b : Fin r → Deck R.val) :
    Subgroup (MappingClass P M) :=
  MulAction.stabilizer (MappingClass P M) (fun i => referenceWordClass (b i))

/-- A geometric marking belongs to the original ordered, unoriented cut
stabilizer precisely when it preserves each actual conjugacy class. -/
theorem markingClassOf_mem_referenceOrderedTupleStabilizer {r : ℕ} (b : Fin r → Deck R.val)
    (a : M.geometricAut) :
    mappingClassOf P M a ∈ referenceOrderedTupleStabilizer M b ↔
      ∀ i, pslConjugateOrInverse (b i) (a.val (b i)) := by
  change (mappingClassOf P M a • (fun i => referenceWordClass (b i))) = _ ↔ _
  rw [funext_iff]
  simp only [Pi.smul_apply, markingClassOf_referenceWordClass, referenceWordClass_eq_iff]
  exact forall_congr' fun _ => ⟨(pslConjugateOrInverse_equivalence (Γ := R.val)).symm,
    (pslConjugateOrInverse_equivalence (Γ := R.val)).symm⟩

/-- Explicit index for distinct ordered reference tuples in the geometric
marking orbit. An edge slot remains fixed throughout the orbit count. -/
def referenceOrderedTupleOrbitEquiv {r : ℕ} (b : Fin r → Deck R.val) :
    MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (b i)) ≃
      MappingClass P M ⧸ referenceOrderedTupleStabilizer M b :=
  MulAction.orbitEquivQuotientStabilizer (MappingClass P M) _

end WP.V5.GenuineChildCut
