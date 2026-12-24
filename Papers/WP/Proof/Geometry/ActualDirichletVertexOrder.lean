import Papers.WP.Proof.Geometry.PlanarHullDimension
import Papers.WP.Proof.Geometry.ExtremeArgumentInjection
import Papers.WP.Proof.Geometry.FiniteKeyEnumeration
import Papers.WP.Proof.Geometry.ActualDirichletVertexRegion
import Mathlib.Logic.Equiv.Fin.Rotate

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.PlanarVertices

namespace WP.Geometry.HyperbolicDirichlet

theorem dirichletVertices_not_collinear (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ¬ Collinear ℝ (dirichletVertices Γ o F : Set ℂ) :=
  not_collinear_of_hull_interior _ (klein o) (klein_center_interior_vertex_hull Γ hf o F hD)

theorem three_le_dirichletVertices_card (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    3 ≤ (dirichletVertices Γ o F).card :=
  three_le_card_of_hull_interior _ (klein o) (klein_center_interior_vertex_hull Γ hf o F hD)

/-- The actual vertex arguments are proved distinct before sorting them. -/
theorem dirichletVertexArguments_injOn (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Set.InjOn (fun w : ℂ => (w - klein o).arg) (dirichletVertices Γ o F : Set ℂ) := by
  rw [coe_dirichletVertices]
  exact arg_injOn_extremePoints _ (klein o) (klein_center_interior_full Γ o F hD)

/-- Sorting all actual extreme vertices by their original arguments about `klein o`.
Ideal vertices are included; this does not yet assert that consecutive chords are edges. -/
def dirichletVertexEnumeration (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Fin (dirichletVertices Γ o F).card ≃ dirichletVertices Γ o F :=
  increasingEnumeration _ (fun w : ℂ => (w - klein o).arg) (dirichletVertexArguments_injOn Γ o F hD)

def orderedDirichletVertex (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : ℂ :=
  dirichletVertexEnumeration Γ o F hD i

theorem orderedDirichletVertex_arg_strictMono (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    StrictMono (fun i => (orderedDirichletVertex Γ o F hD i - klein o).arg) :=
  increasingEnumeration_strictMono _ _ (dirichletVertexArguments_injOn Γ o F hD)

theorem orderedDirichletVertex_arg_reverse_strictAnti (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    StrictAnti (fun i => (orderedDirichletVertex Γ o F hD (Fin.rev i) - klein o).arg) :=
  (orderedDirichletVertex_arg_strictMono Γ o F hD).comp_strictAnti Fin.rev_strictAnti

theorem orderedDirichletVertex_injective (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Function.Injective (orderedDirichletVertex Γ o F hD) :=
  increasingEnumeration_injective _ _ (dirichletVertexArguments_injOn Γ o F hD)

theorem orderedDirichletVertex_range (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Set.range (orderedDirichletVertex Γ o F hD) = (dirichletVertices Γ o F : Set ℂ) :=
  increasingEnumeration_range _ _ (dirichletVertexArguments_injOn Γ o F hD)

theorem orderedDirichletVertex_mem_extremePoints (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    orderedDirichletVertex Γ o F hD i ∈ (fullKleinPolyhedron Γ o F).extremePoints ℝ := by
  apply (mem_dirichletVertices_iff Γ o F _).mp
  exact (dirichletVertexEnumeration Γ o F hD i).2

theorem orderedDirichletVertex_mem_frontier (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    orderedDirichletVertex Γ o F hD i ∈ frontier (fullKleinPolyhedron Γ o F) := by
  have hv := orderedDirichletVertex_mem_extremePoints Γ o F hD i
  rw [frontier, (isClosed_fullKleinPolyhedron Γ o F).closure_eq]
  exact ⟨extremePoints_subset hv, fun hi =>
    Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hv⟩

theorem convexHull_orderedDirichletVertex_range (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    convexHull ℝ (Set.range (orderedDirichletVertex Γ o F hD)) = fullKleinPolyhedron Γ o F := by
  rw [orderedDirichletVertex_range, convexHull_dirichletVertices Γ hf o F hD]

theorem orderedDirichletVertex_retains_ideal (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (w : ℂ)
    (hw : w ∈ fullKleinPolyhedron Γ o F) (hwn : ‖w‖ = 1) :
    ∃ i, orderedDirichletVertex Γ o F hD i = w := by
  have hv := unit_circle_point_mem_dirichletVertices Γ hf o F hD w hw hwn
  have hr : w ∈ Set.range (orderedDirichletVertex Γ o F hD) := by
    rw [orderedDirichletVertex_range]
    exact hv
  exact hr

theorem orderedDirichletVertex_adjacent_ne (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    orderedDirichletVertex Γ o F hD i ≠ orderedDirichletVertex Γ o F hD
      (finRotate (dirichletVertices Γ o F).card i) := by
  have hn : 1 < (dirichletVertices Γ o F).card := by
    have := three_le_dirichletVertices_card Γ hf o F hD
    omega
  let : NeZero (dirichletVertices Γ o F).card := ⟨by omega⟩
  intro heq
  have hi := orderedDirichletVertex_injective Γ o F hD heq
  rw [finRotate_apply] at hi
  have hone : (1 : Fin (dirichletVertices Γ o F).card) = 0 :=
    add_left_cancel (show i + 1 = i + 0 by simpa only [add_zero] using hi.symm)
  have hv := congrArg Fin.val hone
  change 1 % (dirichletVertices Γ o F).card = 0 at hv
  rw [Nat.mod_eq_of_lt hn] at hv
  omega

theorem orderedDirichletVertex_chord_subset (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i j : Fin (dirichletVertices Γ o F).card) :
    segment ℝ (orderedDirichletVertex Γ o F hD i) (orderedDirichletVertex Γ o F hD j) ⊆
      fullKleinPolyhedron Γ o F :=
  (convex_fullKleinPolyhedron Γ o F).segment_subset
    (extremePoints_subset (orderedDirichletVertex_mem_extremePoints Γ o F hD i))
    (extremePoints_subset (orderedDirichletVertex_mem_extremePoints Γ o F hD j))

/-- Original-group producer of a full, injective argument-sorted vertex enumeration.
Cyclic supporting-edge identities remain a separate geometry obligation. -/
theorem exists_actual_argument_ordered_dirichlet_vertices (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        3 ≤ (dirichletVertices Γ o F).card ∧
        ¬ Collinear ℝ (dirichletVertices Γ o F : Set ℂ) ∧
        Function.Injective (orderedDirichletVertex Γ o F hD) ∧
        StrictMono (fun i => (orderedDirichletVertex Γ o F hD i - klein o).arg) ∧
        Set.range (orderedDirichletVertex Γ o F hD) = (fullKleinPolyhedron Γ o F).extremePoints ℝ ∧
        convexHull ℝ (Set.range (orderedDirichletVertex Γ o F hD)) = fullKleinPolyhedron Γ o F := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  refine ⟨o, ho, F, hD, three_le_dirichletVertices_card Γ hf o F hD,
    dirichletVertices_not_collinear Γ hf o F hD, orderedDirichletVertex_injective Γ o F hD,
    orderedDirichletVertex_arg_strictMono Γ o F hD, ?_,
    convexHull_orderedDirichletVertex_range Γ hf o F hD⟩
  rw [orderedDirichletVertex_range, coe_dirichletVertices]

end WP.Geometry.HyperbolicDirichlet
