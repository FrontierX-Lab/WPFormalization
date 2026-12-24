import Papers.WP.Proof.Topology.CanonicalOrientableDiskAttachment
import Papers.WP.Proof.Topology.RationalSingleDiskSingularEuler

/-! True rational singular Euler characteristic of the original standard orientable model. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace WP.Topology.CanonicalOrientableEuler

open LeanEval.Topology.ClassificationOfSurfaces
open WP.Topology.CanonicalOrientableBoundary

local instance vertexTopology (b : ℕ) : TopologicalSpace (Vertex b) := ⊥
local instance vertexDiscrete (b : ℕ) : DiscreteTopology (Vertex b) := ⟨rfl⟩
local instance edgeTopology (p b : ℕ) : TopologicalSpace (Edge p b) := ⊥
local instance edgeDiscrete (p b : ℕ) : DiscreteTopology (Edge p b) := ⟨rfl⟩

/-- Every rational singular homology group of this same original quotient is finite. -/
theorem model_homology_finite (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (n : ℕ) :
    Module.Finite ℚ (RationalHomology.group (Model p b) n) := by
  have : T2Space (Model p b) := orientable_quotient_t2 p b hvalid
  exact RationalSingleDisk.total_finite (graphData p b hvalid) (attachment p b hvalid) n

theorem model_homology_higher_zero (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) (n : ℕ) :
    CategoryTheory.Limits.IsZero (RationalHomology.group (Model p b) (n + 3)) := by
  have : T2Space (Model p b) := orientable_quotient_t2 p b hvalid
  exact RationalSingleDisk.total_higher_isZero (graphData p b hvalid) (attachment p b hvalid) n

/-- An alias of the existing singular homology Euler expression, never a new cell-count Euler. -/
def modelEuler (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) : ℤ := by
  letI := orientable_quotient_t2 p b hvalid
  exact RationalSingleDisk.singularEuler (graphData p b hvalid) (attachment p b hvalid)

theorem modelEuler_finrank (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    modelEuler p b hvalid =
      (Module.finrank ℚ (RationalHomology.group (Model p b) 0) : ℤ) -
        Module.finrank ℚ (RationalHomology.group (Model p b) 1) +
        Module.finrank ℚ (RationalHomology.group (Model p b) 2) := rfl

/-- Direct application of the proved graph-plus-one-disk singular Euler theorem. -/
theorem modelEuler_eq (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    modelEuler p b hvalid = (2 : ℤ) - 2 * (p : ℤ) - (b : ℤ) := by
  have : T2Space (Model p b) := orientable_quotient_t2 p b hvalid
  have he := RationalSingleDisk.euler_counts (graphData p b hvalid) (attachment p b hvalid)
  rw [vertex_card, edge_card] at he
  push_cast at he
  exact he.trans (by ring)

/-- The final statement mentions only actual rational singular homology of the original model. -/
theorem orientable_singular_euler (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    (Module.finrank ℚ (RationalHomology.group (Quot (OrientableRel p b)) 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group (Quot (OrientableRel p b)) 1) +
      Module.finrank ℚ (RationalHomology.group (Quot (OrientableRel p b)) 2) =
        (2 : ℤ) - 2 * (p : ℤ) - (b : ℤ) :=
  (modelEuler_finrank p b hvalid).symm.trans (modelEuler_eq p b hvalid)

end WP.Topology.CanonicalOrientableEuler
