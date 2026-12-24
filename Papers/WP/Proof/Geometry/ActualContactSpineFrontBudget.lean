import Papers.WP.Proof.Geometry.ActualContactFrontPhysicalPaths
import Papers.WP.Proof.Geometry.ActualContactRecordedThreeEdges
import Papers.WP.Proof.Geometry.ActualCompleteBorderedMatrixLift
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Whole
import Papers.WP.Proof.Topology.FiniteCyclicInterval

/-! The exact physical deformation moves the real contact spine to its
limiting fronts. The original joining geodesic then has zero contribution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Classification
open WP.External.ShortRegularNeighborhoodGeometry WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration WP.V5.Stage1.LeafNeighborhood
open WP.V5.Stage1.SourceLoops

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hFinite : OrbitSurface.area Γ univ ≠ ⊤)

local notation "B" => CompleteFiniteType.completeBorderedGeometry Γ hFinite
local notation "M" => CompleteFiniteType.completeBorderedGeometry_originalMatrixLift Γ hFinite
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics
local notation "L" => sourceLoopStraightening B rfl M
local notation "π" => OrbitSurface.projection Γ

private def contactBridgeVertices (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) :
    Fin 2 → C(unitInterval, OrbitSurface Γ) :=
  ![⟨fun s => retractingContactBridge Γ a ha ell (0, s),
      (retractingContactBridge Γ a ha ell).continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨fun s => retractingContactBridge Γ a ha ell (ell, s),
      (retractingContactBridge Γ a ha ell).continuous.comp
        (continuous_const.prodMk continuous_id)⟩]

omit [DiscreteTopology ↥Γ] [IsCancelSMul ↥Γ ℍ] in
private lemma contactBridgeVertices_at_zero_injective (a : ℝ → ℍ) (ha : Isometry a)
    (ell : ℝ) (hAB : π (a 0) ≠ π (a ell)) :
    Function.Injective (fun j => contactBridgeVertices Γ a ha ell j 0) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · change retractingContactBridge Γ a ha ell (0, 0) =
      retractingContactBridge Γ a ha ell (ell, 0) at hij
    rw [retractingContactBridge_start, retractingContactBridge_start] at hij
    exact (hAB hij).elim
  · change retractingContactBridge Γ a ha ell (ell, 0) =
      retractingContactBridge Γ a ha ell (0, 0) at hij
    rw [retractingContactBridge_start, retractingContactBridge_start] at hij
    exact (hAB hij.symm).elim
  · rfl

omit [IsCancelSMul ↥Γ ℍ] in
private theorem retractingContactBridge_final_zero_lipschitz
    (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) :
    LipschitzWith 0 (fun t => retractingContactBridge Γ a ha ell (t, 1)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [retractingContactBridge_finish, retractingContactBridge_finish, dist_self]
  exact mul_nonneg (by norm_num) dist_nonneg

set_option maxHeartbeats 1200000 in
-- The finite literal edge vectors elaborate in the complete geometric double.
/-- Advancing the two physically distinct waists and collapsing the genuine
joining segment bounds every tightened essential frontier together. -/
theorem actual_connecting_contact_spine_front_budget
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (A H : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (hH : 2 < |Matrix.trace H.val|)
    (hAG : A ∈ Γ) (hHG : H ∈ Γ) (u v r s : ℝ)
    (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) (hAB : π (a 0) ≠ π (a ell))
    (G : RecordedThreeEdges N ![0, 0, 0] ![translationLength A, translationLength H, ell]
      ![fun t => π (hyperbolicAxis A hA (u + t)),
        fun t => π (hyperbolicAxis H hH (v + t)), π ∘ a])
    (hLeft : ∀ t, advancingWaist Γ A hA r u (0, t) =
      retractingContactBridge Γ a ha ell (0, t))
    (hRight : ∀ t, advancingWaist Γ H hH s v (0, t) =
      retractingContactBridge Γ a ha ell (ell, t)) :
    (∑ b ∈ essentialGeodesics B N D CY rfl L, (B).curves.length b) ≤
      2*(Real.cosh r*translationLength A + Real.cosh s*translationLength H) := by
  let p := ![advancingWaist Γ A hA r u, advancingWaist Γ H hH s v,
    retractingContactBridge Γ a ha ell]
  let k : Fin 3 → ℝ≥0 := ![⟨Real.cosh r, (Real.cosh_pos r).le⟩,
    ⟨Real.cosh s, (Real.cosh_pos s).le⟩, 0]
  have h := G.frontier_length_le_moving_vertices B N D CY rfl L ![0, 1, 0] ![0, 1, 1]
    p (contactBridgeVertices Γ a ha ell) (contactBridgeVertices_at_zero_injective Γ a ha ell hAB)
    (fun e t => by
      fin_cases e
      · exact advancingWaist_start Γ A hA r u t
      · exact advancingWaist_start Γ H hH s v t
      · exact retractingContactBridge_start Γ a ha ell t)
    (fun e t => by fin_cases e <;> first | exact hLeft t | exact hRight t | rfl)
    (fun e t => by
      fin_cases e
      · change advancingWaist Γ A hA r u (translationLength A, t) =
          retractingContactBridge Γ a ha ell (0, t)
        simpa only [zero_add] using (advancingWaist_period Γ A hA hAG r u t 0).trans (hLeft t)
      · change advancingWaist Γ H hH s v (translationLength H, t) =
          retractingContactBridge Γ a ha ell (ell, t)
        simpa only [zero_add] using (advancingWaist_period Γ H hH hHG s v t 0).trans (hRight t)
      · rfl) k
    (fun e => by
      fin_cases e
      · exact advancingWaist_final_lipschitz Γ A hA r u
      · exact advancingWaist_final_lipschitz Γ H hH s v
      · exact retractingContactBridge_final_zero_lipschitz Γ a ha ell)
  apply h.trans_eq
  rw [Fin.sum_univ_three]
  change 2*(Real.cosh r*(translationLength A-0) +
    Real.cosh s*(translationLength H-0) + 0*(ell-0)) = _
  ring

set_option maxHeartbeats 1200000 in
-- The finite literal edge vectors elaborate in the complete geometric double.
/-- Advancing a single genuine returning waist retains intermediate
contacts at both original endpoints and collapses the bridge. The two
waist segments carry one full physical turn. -/
theorem actual_returning_contact_spine_front_budget
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (hAG : A ∈ Γ) (u b r : ℝ)
    (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) (hAB : π (a 0) ≠ π (a ell))
    (G : RecordedThreeEdges N ![0, b, 0] ![b, translationLength A, ell]
      ![fun t => π (hyperbolicAxis A hA (u + t)),
        fun t => π (hyperbolicAxis A hA (u + t)), π ∘ a])
    (hLeft : ∀ t, advancingWaist Γ A hA r u (0, t) =
      retractingContactBridge Γ a ha ell (0, t))
    (hRight : ∀ t, advancingWaist Γ A hA r u (b, t) =
      retractingContactBridge Γ a ha ell (ell, t)) :
    (∑ b ∈ essentialGeodesics B N D CY rfl L, (B).curves.length b) ≤
      2*Real.cosh r*translationLength A := by
  let p := ![advancingWaist Γ A hA r u, advancingWaist Γ A hA r u,
    retractingContactBridge Γ a ha ell]
  let k : Fin 3 → ℝ≥0 := ![⟨Real.cosh r, (Real.cosh_pos r).le⟩,
    ⟨Real.cosh r, (Real.cosh_pos r).le⟩, 0]
  have h := G.frontier_length_le_moving_vertices B N D CY rfl L ![0, 1, 0] ![1, 0, 1]
    p (contactBridgeVertices Γ a ha ell) (contactBridgeVertices_at_zero_injective Γ a ha ell hAB)
    (fun e t => by
      fin_cases e
      · exact advancingWaist_start Γ A hA r u t
      · exact advancingWaist_start Γ A hA r u t
      · exact retractingContactBridge_start Γ a ha ell t)
    (fun e t => by fin_cases e <;> first | exact hLeft t | exact hRight t | rfl)
    (fun e t => by
      fin_cases e
      · exact hRight t
      · change advancingWaist Γ A hA r u (translationLength A, t) =
          retractingContactBridge Γ a ha ell (0, t)
        simpa only [zero_add] using (advancingWaist_period Γ A hA hAG r u t 0).trans (hLeft t)
      · rfl) k
    (fun e => by
      fin_cases e
      · exact advancingWaist_final_lipschitz Γ A hA r u
      · exact advancingWaist_final_lipschitz Γ A hA r u
      · exact retractingContactBridge_final_zero_lipschitz Γ a ha ell)
  apply h.trans_eq
  rw [Fin.sum_univ_three]
  change 2*(Real.cosh r*(b-0) + Real.cosh r*(translationLength A-b) + 0*(ell-0)) = _
  ring

end WP.V5.Stage1.FermiCollar
