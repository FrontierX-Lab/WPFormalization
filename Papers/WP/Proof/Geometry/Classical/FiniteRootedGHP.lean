import Papers.WP.Proof.Geometry.CompactGHPMetric.Triangle
import Papers.WP.Proof.Geometry.CompactGHPMetric.Symmetry

/-! The original compact, rooted GHP metric properties for the sum of
root distance, Hausdorff distance and full Lévy–Prokhorov distance.
Compatible disjoint-sum ambient metrics realize the triangle and
separation arguments on the whole compact carriers. -/
noncomputable section
namespace WP.V5.MeasuredGeometry.Classical

/-- Original SUM-cost compact rooted GHP properties, with the ORIGINAL
bijective whole-carrier rooted measured isometry and no support restriction. -/
theorem compact_finite_rooted_ghp :
    ∀ X Y Z : CompactPointedMeasured,
      0 ≤ compactGHP X.toPointedMeasured Y.toPointedMeasured ∧
      compactGHP X.toPointedMeasured Y.toPointedMeasured =
        compactGHP Y.toPointedMeasured X.toPointedMeasured ∧
      compactGHP X.toPointedMeasured Z.toPointedMeasured ≤
        compactGHP X.toPointedMeasured Y.toPointedMeasured +
          compactGHP Y.toPointedMeasured Z.toPointedMeasured ∧
      (compactGHP X.toPointedMeasured Y.toPointedMeasured = 0 ↔
        RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) := by
  intro X Y Z
  exact ⟨compact_ghp_nonneg X Y, compact_ghp_symm X Y,
    compact_ghp_triangle X Y Z, compact_ghp_eq_zero_iff X Y⟩

end WP.V5.MeasuredGeometry.Classical
