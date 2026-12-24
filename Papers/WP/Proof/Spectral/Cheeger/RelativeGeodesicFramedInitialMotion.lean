import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion

/-! Initial motions with the original straightening coordinates on the actual cut. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z

/-- Compose the original successive motion data with the very same frames
and lifted initial and terminal curves used by the placement consumer. -/
theorem exists_framed_initial_placement_of_successive_motions {n : ℕ}
    (step : ℕ → CompactCutIsotopy Γ C)
    (trace : Fin n → StraighteningTrace) (frame : Fin n → SL(2, ℝ))
    (terminal : ℕ → Fin n → LiftedCurve)
    (hPlace : ∀ i (s : unitInterval),
      (step i.val).coverLift
        (1, (CompactCutIsotopy.identity.iterate step i.val).coverLift
          (1, frame i • (trace i).initialPoint s.val)) =
        frame i • (trace i).curvePoint (terminal 0 i) s.val)
    (hFixed : ∀ i k, i.val < k → k < n → ∀ (s t : unitInterval),
      (step k).map t.val (OrbitSurface.projection Γ
        (frame i • (trace i).curvePoint (terminal 0 i) s.val)) =
        OrbitSurface.projection Γ (frame i • (trace i).curvePoint (terminal 0 i) s.val)) :
    ∃ A : CompactCutIsotopy Γ C, ∀ i (t : unitInterval),
      A.coverLift (1, frame i • (trace i).initialPoint t.val) =
        frame i • (trace i).curvePoint (terminal 0 i) t.val :=
  exists_initial_cut_placement_of_successive_motions step
    (fun i s => frame i • (trace i).initialPoint s.val)
    (fun i s => frame i • (trace i).curvePoint (terminal 0 i) s.val) hPlace hFixed

/-- Combine the original non-null endpoint placements with the remaining
disk motion, preserving the actual lifts of protected terminal curves. -/
theorem exists_framed_initial_placement_of_two_motions {n : ℕ}
    (fixedCurves : Set (Fin n)) (A B : CompactCutIsotopy Γ C)
    (trace : Fin n → StraighteningTrace) (frame : Fin n → SL(2, ℝ))
    (terminal : ℕ → Fin n → LiftedCurve)
    (hFirst : ∀ i ∈ fixedCurves, ∀ (s : unitInterval),
      A.coverLift (1, frame i • (trace i).initialPoint s.val) =
        frame i • (trace i).curvePoint (terminal 0 i) s.val)
    (hFixed : ∀ i ∈ fixedCurves, ∀ (s t : unitInterval),
      B.map t.val (OrbitSurface.projection Γ
        (frame i • (trace i).curvePoint (terminal 0 i) s.val)) =
        OrbitSurface.projection Γ (frame i • (trace i).curvePoint (terminal 0 i) s.val))
    (hSecond : ∀ i ∉ fixedCurves, ∀ (s : unitInterval),
      B.coverLift (1, A.coverLift (1, frame i • (trace i).initialPoint s.val)) =
        frame i • (trace i).curvePoint (terminal 0 i) s.val) :
    ∃ motion : CompactCutIsotopy Γ C, ∀ i (s : unitInterval),
      motion.coverLift (1, frame i • (trace i).initialPoint s.val) =
        frame i • (trace i).curvePoint (terminal 0 i) s.val := by
  refine ⟨A.followedBy B, ?_⟩
  intro i s
  rw [A.coverLift_followedBy]
  by_cases hi : i ∈ fixedCurves
  · rw [hFirst i hi s]
    exact B.coverLift_eq_self_of_projected_fixed _ (hFixed i hi s) 1
  · exact hSecond i hi s

end WP.Spectral.RelativeGeodesic
