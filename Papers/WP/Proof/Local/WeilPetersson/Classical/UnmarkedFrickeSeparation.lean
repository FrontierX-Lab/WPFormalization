import Papers.WP.Proof.Local.BorderedSource.TotalFaces
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ClosedOrbits

/-! Countable Borel separation in the original labelled unmarked quotient.
The original projection is open, and the actual geometric marking orbits
are closed by compact reduction of conjugating frames and finite generation. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.WeilPetersson.Classical
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedSource

/-- Countable separation for the SAME UNMARKED total moduli quotient and
its ORIGINAL topological Borel sigma algebra. Finite ineffective isotropy is
retained; no augmented internal-pinching stratum or extra existence premise. -/
theorem unmarked_fricke_countably_separated {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (Z : Set (Fin n)) :
    @MeasurableSpace.CountablySeparated (TotalModuli P Z) (borel (TotalModuli P Z)) := by
  exact actual_unmarked_fricke_countably_separated P Z

end WP.V5.Local.WeilPetersson.Classical
