import Papers.WP.Proof.Local.WeilPetersson.MarkingQuotient
import Papers.WP.Proof.Spectral.Cusps.CuspSplit

/-! The same actual PSL surface with literal labeled cusp ends, transported
from the existing actual free SL quotient atlas through a coherent lift.
The period-one parabolic may have either sign in SL. No numerical cusp count
or independently selected cylinder map replaces the actual atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Task2.CriticalMoving

/-- Ordinary same-group geometric end data. Its generators are exactly the
labeled primitive maximal-parabolic classes, and its atlas has actual injected
disjoint tails with compact-core complement. No inhabitant is supplied. -/
structure LabelledCuspGeometry (Γ : SurfaceGroup) (n : ℕ) where
  lift : SL2Lift (Deck Γ)
  discrete : DiscreteTopology lift.group
  free : IsCancelSMul lift.group ℍ
  atlas : Cusps.CuspAtlas lift.group
  labels : Fin n ≃ Fin atlas.count
  peripheral : PeripheralSystem Γ n
  generator_eq : ∀ j,
    (peripheral.generator j : PSL2) =
      (lift.equivalence (atlas.generator (labels j)) : PSL2)

/-- The literal source-PSL projection of the labeled actual cusp chart.
There is no map supplied as an additional geometric field. -/
def labelledCuspTail {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
    (j : Fin n) (p : Cusps.Cylinder (C.atlas.height (C.labels j))) : OrbitSurface Γ :=
  projection Γ ((QuotientGroup.mk (C.atlas.scaling (C.labels j)) : PSL2) •
    Cusps.upperPoint p.val.1
      ⟨p.val.2, lt_trans (C.atlas.height_pos (C.labels j)) p.property.2⟩)

end WP.V5.Local.WPSource
