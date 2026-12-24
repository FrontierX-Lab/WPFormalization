import Papers.WP.Proof.Local.WeilPetersson.FNCoordinates
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The group is the actual geometric automorphism subgroup modulo exactly
the inner changes. Its action is pinned on every representative by inverse
precomposition. No unrelated group, action or orbit catalog can be substituted.
The ordinary closure/descent/continuity certificates have no supplied instance. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
namespace WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)

theorem geometricMarkingChange_one : GeometricMarkingChange P (1 : MulAut (Deck R.val)) := by
  constructor
  · intro j
    exact ⟨1, by simp⟩
  · exact ⟨Homeomorph.refl _, isotopicToIdentity_refl, fun _ _ => rfl⟩

/-- The forgetful quotient is fixed by the actual raw representation map. -/
def forgetMarking : MarkedClass P → UnmarkedClass P :=
  Quot.lift (toUnmarkedClass (P := P)) (by
    intro rho sigma h
    apply Quot.sound
    rcases h with ⟨a, ha⟩
    exact ⟨1, geometricMarkingChange_one P, a, by simpa using ha⟩)

@[simp] theorem forgetMarking_rep (rho : MarkedRepresentation P) :
    forgetMarking P (toMarkedClass rho) = toUnmarkedClass rho := rfl

theorem continuous_forgetMarking : Continuous (forgetMarking P) :=
  continuous_quot_lift _ continuous_quot_mk

instance unmarkedBorel : BorelSpace (UnmarkedClass P) := ⟨rfl⟩

theorem measurable_forgetMarking : Measurable (forgetMarking P) :=
  (continuous_forgetMarking P).measurable

/-- Ordinary actual geometric/inner subgroup certificates. Membership is
specified in both directions; all geometric and all inner changes are present. -/
structure GeometricMarkingGroup where
  geometricAut : Subgroup (MulAut (Deck R.val))
  geometric_mem : ∀ a, a ∈ geometricAut ↔ GeometricMarkingChange P a
  all_inner : ∀ b : Deck R.val, MulAut.conj b ∈ geometricAut
  inner : Subgroup geometricAut
  inner_mem : ∀ a : geometricAut, a ∈ inner ↔
    ∃ b : Deck R.val, a.val = MulAut.conj b
  inner_normal : inner.Normal

/-- Actual Out/MCG quotient, with basepoint changes removed first. -/
def MappingClass (M : GeometricMarkingGroup P) := M.geometricAut ⧸ M.inner

instance mappingClassGroup (M : GeometricMarkingGroup P) : Group (MappingClass P M) := by
  letI := M.inner_normal
  exact inferInstanceAs (Group (M.geometricAut ⧸ M.inner))

def mappingClassOf (M : GeometricMarkingGroup P) : M.geometricAut →* MappingClass P M := by
  letI := M.inner_normal
  exact QuotientGroup.mk' M.inner

/-- Literal inverse precomposition of the same actual homomorphism. -/
def precompose {M : GeometricMarkingGroup P} (a : M.geometricAut)
    (rho : MarkedRepresentation P) : Representation R :=
  ⟨rho.val.hom.comp a.val.symm.toMonoidHom⟩

/-- Ordinary MCG descent data. The action field has no freedom once its
formula on every group and marked representative is imposed. Orbit fibres
are the full ordinary marking quotient, never a paper-specific orbit sum. -/
structure InversePrecompositionAction (M : GeometricMarkingGroup P) where
  admissible : ∀ (a : M.geometricAut) (rho : MarkedRepresentation P),
    Admissible P (precompose P a rho)
  action : MulAction (MappingClass P M) (MarkedClass P)
  on_representatives : ∀ (a : M.geometricAut) (rho : MarkedRepresentation P),
    action.smul (mappingClassOf P M a) (toMarkedClass rho) =
      toMarkedClass ⟨precompose P a rho, admissible a rho⟩
  continuous : ∀ a : MappingClass P M, Continuous (action.smul a)
  orbit_fibres : ∀ x y : MarkedClass P,
    forgetMarking P x = forgetMarking P y ↔
      ∃ a : MappingClass P M, action.smul a x = y

def move {M : GeometricMarkingGroup P} (C : InversePrecompositionAction P M)
    (a : MappingClass P M) (x : MarkedClass P) : MarkedClass P := C.action.smul a x

/-- The stabilizer is computed from that same pinned action. In particular
it retains any ineffective MCG kernel after inner automorphisms are removed. -/
def actualStabilizer {M : GeometricMarkingGroup P}
    (C : InversePrecompositionAction P M) (x : MarkedClass P) :
    Subgroup (MappingClass P M) := by
  letI := C.action
  exact MulAction.stabilizer (MappingClass P M) x

end WP.V5.Local.WPSource
