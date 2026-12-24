import Papers.WP.Proof.Local.BorderedWP.Coordinates
import Papers.WP.Proof.Local.WeilPetersson.MarkingQuotient

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
namespace WP.V5.Local.BorderedWP
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ)

def forgetMarking : MarkedClass P L → Moduli P L :=
  Quot.lift (toModuli (P := P)) (by
    intro rho sigma h
    apply Quot.sound
    rcases h with ⟨a,ha⟩
    exact ⟨1,WPSource.geometricMarkingChange_one P,a,by simpa using ha⟩)

@[simp] theorem forgetMarking_rep (rho : MarkedRepresentation P L) :
    forgetMarking P L (toMarkedClass rho) = toModuli rho := rfl

theorem continuous_forgetMarking : Continuous (forgetMarking P L) :=
  continuous_quot_lift _ continuous_quot_mk

theorem measurable_forgetMarking : Measurable (forgetMarking P L) :=
  (continuous_forgetMarking P L).measurable

def precompose {M : WPSource.GeometricMarkingGroup P} (a : M.geometricAut)
    (rho : MarkedRepresentation P L) : Representation R :=
  ⟨rho.val.hom.comp a.val.symm.toMonoidHom⟩

/-- The ordinary MCG is the SAME actual reference geometricAut/inner quotient.
Every representative action is forced to be inverse precomposition. -/
structure InversePrecompositionAction (M : WPSource.GeometricMarkingGroup P) where
  admissible : ∀ (a : M.geometricAut) (rho : MarkedRepresentation P L),
    MixedAdmissible P L (precompose P L a rho)
  action : MulAction (WPSource.MappingClass P M) (MarkedClass P L)
  on_representatives : ∀ (a : M.geometricAut) (rho : MarkedRepresentation P L),
    action.smul (WPSource.mappingClassOf P M a) (toMarkedClass rho) =
      toMarkedClass ⟨precompose P L a rho,admissible a rho⟩
  continuous : ∀ a : WPSource.MappingClass P M, Continuous (action.smul a)
  orbit_fibres : ∀ x y : MarkedClass P L,
    forgetMarking P L x = forgetMarking P L y ↔
      ∃ a : WPSource.MappingClass P M, action.smul a x = y

def move {M : WPSource.GeometricMarkingGroup P} (C : InversePrecompositionAction P L M)
    (a : WPSource.MappingClass P M) (x : MarkedClass P L) : MarkedClass P L := C.action.smul a x

def actualStabilizer {M : WPSource.GeometricMarkingGroup P} (C : InversePrecompositionAction P L M)
    (x : MarkedClass P L) : Subgroup (WPSource.MappingClass P M) := by
  let := C.action
  exact MulAction.stabilizer (WPSource.MappingClass P M) x

end WP.V5.Local.BorderedWP
