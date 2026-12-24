import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FrickeCoreGeometricLimit
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualZeroFrickeCompactWords

/-! Full fixed-length Fricke compactness for evaluated original deck words,
with positive lengths and cusps in the same physical core. -/

noncomputable section
set_option autoImplicit false

open Set Topology
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP

/-- Every compact original marked representation family at fixed prescribed
lengths reaches any compact PSL set with only finitely many original words. -/
theorem actual_mixed_fricke_finite_compact_words
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (A : Set (MarkedRepresentation P L)) (K : Set PSL2) (hA : IsCompact A) (hK : IsCompact K) :
    {w : Deck R.val | ∃ ρ ∈ A, ρ.val.hom w ∈ K}.Finite :=
  actual_fricke_finite_compact_words_of_local A K hA fun ρ _ =>
    actual_fricke_locally_finite_compact_words_of_geometric_limit ρ K hK
      (fun F _ hF => fricke_geometric_limit_eq_actual_range F id ρ hF)

end WP.V5.Local.BorderedSource
