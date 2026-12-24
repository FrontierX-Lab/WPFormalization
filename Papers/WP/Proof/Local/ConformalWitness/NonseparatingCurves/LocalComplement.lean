import Papers.WP.Proof.Local.ConformalWitness.NonseparatingCurves.CanonicalCircles
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Connected complements in the ACTUAL canonical polygon quotient. The proof
uses its genuine dense open two-cell and complete original side relation. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.NonseparatingCurves

open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex NormalForm
open WP.Topology.CanonicalOrientableEuler WP.Topology.CanonicalOrientableBoundary
open WP.Topology.CanonicalOrientableBoundary.UniformMatching
open WP.Topology.PartialMatchingClassification
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.BasedLoops

/-- Original central loop edges avoid ALL original free boundary circles. -/
theorem loop_arc_avoids_free_boundary (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (e : Edge p b) (hs : start e = none) (hf : finish e = none)
    (hne : ∀ j : Fin b, e ≠ .h j) (s : unitInterval) :
    arc p b e s ∉ freeSideSet p b := by
  intro he
  obtain ⟨j, hj⟩ := mem_iUnion.mp he
  obtain ⟨t, ht⟩ := hj
  have het : arc p b e s = arc p b (.h j) t := ht.symm
  have hends := canonical_distinct_arc_endpoints p b hvalid (hne j) s t het
  have he' : vertex p b hvalid none = vertex p b hvalid (some j) := by
    rcases hends.1 with rfl | rfl <;> rcases hends.2 with rfl | rfl
    · rw [arc_start p b hvalid e, arc_start p b hvalid (.h j), hs] at het
      exact het
    · rw [arc_start p b hvalid e, arc_finish p b hvalid (.h j), hs] at het
      exact het
    · rw [arc_finish p b hvalid e, arc_start p b hvalid (.h j), hf] at het
      exact het
    · rw [arc_finish p b hvalid e, arc_finish p b hvalid (.h j), hf] at het
      exact het
  cases vertex_injective p b hvalid he'

theorem loopA_avoids_free_boundary (x : LoopCircle) :
    loopA.circleMap x ∉ freeSideSet 1 1 := by
  induction x using Quot.ind with
  | _ s =>
    exact loop_arc_avoids_free_boundary 1 1 (Or.inl le_rfl) (.a 0) rfl rfl
      (fun _ h => by cases h) s

theorem loopB_avoids_free_boundary (x : LoopCircle) :
    loopB.circleMap x ∉ freeSideSet 1 1 := by
  induction x using Quot.ind with
  | _ s =>
    exact loop_arc_avoids_free_boundary 1 1 (Or.inl le_rfl) (.b 0) rfl rfl
      (fun _ h => by cases h) s

/-- The actual open disk cell, projected by the original quotient map. -/
def openCell (p b : ℕ) : Set (Model p b) :=
  Quot.mk (OrientableRel p b) '' {z : Complex.ClosedUnitDisc | ‖z.val‖ < 1}

theorem closedDisc_interior_dense :
    Dense {z : Complex.ClosedUnitDisc | ‖z.val‖ < 1} := by
  have hi : Subtype.val '' {z : Complex.ClosedUnitDisc | ‖z.val‖ < 1} =
      Metric.ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_ball_zero_iff.mpr hx
    · intro hz
      have hnorm := mem_ball_zero_iff.mp hz
      exact ⟨⟨z, mem_closedBall_zero_iff.mpr (le_of_lt hnorm)⟩, hnorm, rfl⟩
  intro z
  rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image, hi,
    closure_ball (0 : ℂ) one_ne_zero]
  exact z.property

/-- Genuine quotient density, not an imposed cell-topology or CW field. -/
theorem openCell_dense (p b : ℕ) : Dense (openCell p b) := by
  intro q
  induction q using Quot.ind with
  | _ z =>
    exact image_closure_subset_closure_image continuous_quot_mk
      ⟨z, closedDisc_interior_dense z, rfl⟩

theorem openCell_pathConnected (p b : ℕ) : IsPathConnected (openCell p b) := by
  have hb : IsPathConnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩
  have hc := hb.preimage_coe (Metric.ball_subset_closedBall :
    Metric.ball (0 : ℂ) 1 ⊆ Metric.closedBall 0 1)
  have he : (Subtype.val ⁻¹' Metric.ball (0 : ℂ) 1 : Set Complex.ClosedUnitDisc) =
      {z : Complex.ClosedUnitDisc | ‖z.val‖ < 1} := by
    ext z
    exact mem_ball_zero_iff
  rw [he] at hc
  exact hc.image continuous_quot_mk

/-- Complete normal-form fibers ensure the open cell meets NO skeleton point. -/
theorem openCell_disjoint_skeleton (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b) :
    Disjoint (openCell p b) (skeleton p b) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  let M := matching p b
  have hq : Quot.mk M.relation x = Quot.mk M.relation y := by
    apply (matchingBenchmarkHomeomorph p b).injective
    exact hxy.symm
  rcases (eqvGen_iff_normal M (word_pos p b hvalid) x y).mp
      (Quot.eqvGen_exact hq) with he | hr | hc
  · exact (ne_of_lt hx) (he ▸ hy)
  · obtain ⟨i, _, t, hxt, _⟩ := hr
    exact (ne_of_lt hx) (congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) hxt |>.trans
      (disk_arc_norm M i t))
  · obtain ⟨i, _, _, hxt, _⟩ := hc
    exact (ne_of_lt hx) (congrArg (fun z : Complex.ClosedUnitDisc => ‖z.val‖) hxt |>.trans
      (disk_arc_norm M i 0))

/-- Removing any subset of the actual one-skeleton leaves a CONNECTED set.
This does not assert path connectivity without the required local atlas. -/
theorem skeleton_subset_complement_connected (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
    (C : Set (Model p b)) (hC : C ⊆ skeleton p b) : IsConnected Cᶜ := by
  apply (openCell_pathConnected p b).isConnected.subset_closure
  · intro x hx hxc
    exact Set.disjoint_left.mp (openCell_disjoint_skeleton p b hvalid) hx (hC hxc)
  · intro x _
    exact openCell_dense p b x

theorem free_boundary_subset_skeleton (p b : ℕ) : freeSideSet p b ⊆ skeleton p b := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨t, rfl⟩ := hj
  exact arc_mem_skeleton p b (.h j) t

theorem loopA_range_subset_skeleton : range loopA.circleMap ⊆ skeleton 1 1 := by
  rintro x ⟨t, rfl⟩
  induction t using Quot.ind with
  | _ s => exact arc_mem_skeleton 1 1 (.a 0) s

theorem loopB_range_subset_skeleton : range loopB.circleMap ⊆ skeleton 1 1 := by
  rintro x ⟨t, rfl⟩
  induction t using Quot.ind with
  | _ s => exact arc_mem_skeleton 1 1 (.b 0) s

/-- The ACTUAL open handle interior minus its literal a0 circle is connected. -/
theorem loopA_local_complement_connected :
    IsConnected (freeSideSet 1 1 ∪ range loopA.circleMap)ᶜ :=
  skeleton_subset_complement_connected 1 1 (Or.inl le_rfl) _
    (union_subset (free_boundary_subset_skeleton 1 1) loopA_range_subset_skeleton)

/-- The ACTUAL open handle interior minus its literal b0 circle is connected. -/
theorem loopB_local_complement_connected :
    IsConnected (freeSideSet 1 1 ∪ range loopB.circleMap)ᶜ :=
  skeleton_subset_complement_connected 1 1 (Or.inl le_rfl) _
    (union_subset (free_boundary_subset_skeleton 1 1) loopB_range_subset_skeleton)

end WP.V5.Local.ConformalWitness.NonseparatingCurves
