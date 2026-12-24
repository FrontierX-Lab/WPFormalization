import Papers.WP.Proof.Local.BorderedSource.TotalFaces
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.ActualStandardBorel

/-! Standard Borel regularity for the original raw mixed Fricke locus in
its evaluation topology. The proof identifies the actual reference
quotient class and uses countable changes of the source marking. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.WeilPetersson.Classical
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedSource

/-- The ORIGINAL actual mixed Fricke raw locus is standard Borel in its
existing evaluation/product/subtype topology. Includes the full geometric
marking/core/peripheral dictionary, every fixed zero-pattern face and all
ordinary finite-type degeneracies specified in the source approval. -/
theorem raw_fricke_standard_borel {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (Z : Set (Fin n)) :
    @StandardBorelSpace (TotalRepresentation P Z) (borel (TotalRepresentation P Z)) := by
  exact actual_totalRepresentation_standardBorel R P Z

end WP.V5.Local.WeilPetersson.Classical
