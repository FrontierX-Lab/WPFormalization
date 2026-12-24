import Papers.WP.Proof.Topology.StandardModelHalfAtlas
import Papers.WP.Proof.Local.ConformalWitness.StandardModelAtlasCandidate.Specification

/-! The C0 half-atlas on each original standard orientable model. -/

noncomputable section

namespace WP.V5.Local.ConformalWitness.OrdinaryStandardHalfAtlas

open WP.Topology.CanonicalOrientableBoundary

theorem stock_half_atlas :
    WP.V5.Local.ConformalWitness.StandardModelAtlasCandidate.StandardModelHalfAtlasTarget := by
  intro p b
  cases p with
  | zero =>
    cases b with
    | zero => exact stock_sphere_half_atlas
    | succ b => exact stock_orientable_half_atlas 0 (b + 1) (Or.inr (by omega))
  | succ p => exact stock_orientable_half_atlas (p + 1) b (Or.inl (by omega))

end WP.V5.Local.ConformalWitness.OrdinaryStandardHalfAtlas
