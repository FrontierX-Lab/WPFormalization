import Papers.WP.Proof.Local.Representation.QuotientArea
import Mathlib.GroupTheory.Finiteness

/-! UNINHABITED ordinary candidate only. No family, random law, infinite-area
conclusion, selected generator/window or output geometry is supplied here. -/

namespace WP.V5.Local.ConformalWitness.CovolumeWindows

open Set WP.V5.Local.Representation

/-- Generic finite-covolume Fuchsian finite generation, on the ORIGINAL
effective PSL group and ORIGINAL physical Dirichlet area. No finite-generation
premise, finite-area source family or paper-specific conclusion is included.
This candidate has NO inhabitant theorem or admission. -/
def FiniteAreaFGTarget : Prop :=
  ∀ Gamma : SurfaceGroup, area Gamma univ ≠ ⊤ → Gamma.val.group.FG

end WP.V5.Local.ConformalWitness.CovolumeWindows
