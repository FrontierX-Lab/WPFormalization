import Papers.WP.Proof.AlgebraicGeometry.ActualContractionZariskiAcyclicCover
import Mathlib.Topology.Sheaves.Functors

/-! The actual contraction is a quotient for the structure sheaf on every open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An actual acyclic affine cover identifies the original structure sheaf
with the pushforward of the actual expanded structure sheaf. -/
theorem actualContraction_app_isIso_of_acyclicCover {E X : Scheme.{0}} (c : E ⟶ X)
    [IsProper c] (H : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ActualContractionAcyclicAffineOpen c U)
    (V : X.Opens) : IsIso (c.app V) := by
  let B := { U : X.Opens // ActualContractionAcyclicAffineOpen c U }
  have hB : Opens.IsBasis (Set.range (Subtype.val : B → X.Opens)) := by
    rw [Opens.isBasis_iff_nbhd]
    intro U x hx
    obtain ⟨W, hxW, hW⟩ := H x
    obtain ⟨T, hT, hxT, hTW⟩ := exists_isAffineOpen_mem_and_subset (U := W ⊓ U) ⟨hxW, hx⟩
    exact ⟨T, ⟨⟨T, hW.mono_affine (hTW.trans inf_le_left) hT⟩, rfl⟩, hxT, hTW.trans inf_le_right⟩
  let φ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat c.base).obj E.sheaf := ⟨c.c⟩
  let : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis hB
    (fun U => U.property.cohomology.1)
  let : IsIso c.c := inferInstanceAs (IsIso ((TopCat.Sheaf.forget CommRingCat X).map φ))
  exact inferInstanceAs (IsIso (c.c.app (op V)))

end WP.AlgebraicGeometry.MarkedCurves
