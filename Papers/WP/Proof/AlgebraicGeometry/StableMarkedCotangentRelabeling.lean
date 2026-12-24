import Papers.WP.Proof.AlgebraicGeometry.FourMarkedCotangentBaseChange
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyRelabeling

/-! The actual marked conormal follows the relabelled section. -/

set_option autoImplicit false

open AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The marked conormal after relabelling is the conormal of the same
specified original section. -/
theorem markedCotangent_relabelStableFamily {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    markedCotangent (relabelStableFamily F σ) j = markedCotangent F (σ j) :=
  rfl

end WP.AlgebraicGeometry.MarkedCurves
