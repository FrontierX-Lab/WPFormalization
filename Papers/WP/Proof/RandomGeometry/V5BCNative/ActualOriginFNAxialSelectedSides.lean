import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialLandedSides
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCrossedSidePair

/-! The original finite axial itinerary orders the two physically crossed
sides of each tile by their exact corner indices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Tile" => ActualOriginLiftedFanCell S i
local notation "V[" t "]" => actualOriginLiftedFanVertex S i t
local notation "T[" t "]" => actualOriginLiftedFanTriangle S i t

/-- A cyclic rotation of the original complete lifted fan frame preserves
both the exact triangle hull and its positive orientation. -/
theorem actual_origin_lifted_fan_cyclic_geometry (t : Tile) (k : Fin 3) :
    T[t] = convexHull ℝ ({V[t] k,V[t] (k+1),V[t] (k+2)} : Set ℂ) ∧
      0 < orient (V[t] k) (V[t] (k+1)) (V[t] (k+2)) := by
  let V₀ := V[t]
  have hT : T[t] = convexHull ℝ ({V₀ 0,V₀ 1,V₀ 2} : Set ℂ) := rfl
  have hO : 0 < orient (V₀ 0) (V₀ 1) (V₀ 2) := (actual_origin_lifted_fan_vertex_geometry S i t).2
  have hRotate (A B C : ℂ) :
      convexHull ℝ ({A,B,C} : Set ℂ) = convexHull ℝ ({B,C,A} : Set ℂ) := by
    apply congrArg (convexHull ℝ)
    ext p
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  fin_cases k
  · exact ⟨hT,hO⟩
  · refine ⟨hT.trans (hRotate (V₀ 0) (V₀ 1) (V₀ 2)),?_⟩
    change 0 < orient (V₀ 1) (V₀ 2) (V₀ 0)
    rwa [←orient_cyclic (V₀ 0) (V₀ 1) (V₀ 2)]
  · refine ⟨hT.trans ((hRotate (V₀ 0) (V₀ 1) (V₀ 2)).trans
      (hRotate (V₀ 1) (V₀ 2) (V₀ 0))),?_⟩
    change 0 < orient (V₀ 2) (V₀ 0) (V₀ 1)
    rwa [orient_cyclic (V₀ 2) (V₀ 0) (V₀ 1)]

set_option maxHeartbeats 850000 in
-- The exact intervals and the actual lifted hull have two dependent cyclic shapes.
/-- If a true contact's finite poles are in increasing axial order, its
actual incoming side and outgoing side are identified at the literal
left and right boundary times of that original lifted triangle. -/
theorem actual_origin_fn_axial_selected_lifted_sides (B : SL(2, ℝ)) (t : Tile)
    (rotation : Fin 3) (X : Fin 3 → ℝ)
    (hX : ∀ k, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal (X k)) =
      V[t] (k + rotation))
    (h01 : X 0 < X 1) (h12 : X 1 < X 2) (h0 : X 0 < 0) (h1 : X 1 ≠ 0) (h2 : 0 < X 2)
    (a b : ℝ) (hab : a < b)
    (hI : ∀ r ∈ Ioo a b, klein (B • axis r) ∈ interior T[t])
    (hA : klein (B • axis a) ∉ interior T[t]) (hB : klein (B • axis b) ∉ interior T[t]) :
    let k := (if 0 < X 1 then 0 else 1) + rotation
    klein (B • axis a) ∈ openSegment ℝ (V[t] k) (V[t] (k+1)) ∧
      klein (B • axis b) ∈ openSegment ℝ (V[t] (2+rotation)) (V[t] (0+rotation)) := by
  intro k
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
  let a₀ := K (finiteKleinIdeal (X 0))
  let a₁ := K (finiteKleinIdeal (X 1))
  let a₂ := K (finiteKleinIdeal (X 2))
  let u := if 0 < X 1 then X 0 else X 1
  let v := if 0 < X 1 then X 1 else X 2
  let lo := actualOriginAxisCrossingParameter u v
  let hi := actualOriginAxisCrossingParameter (X 0) (X 2)
  have hT : T[t] = convexHull ℝ ({a₀,a₁,a₂} : Set ℂ) := by
    have h := (actual_origin_lifted_fan_cyclic_geometry S i t rotation).1
    rw [add_comm rotation 1,add_comm rotation 2] at h
    change _ = convexHull ℝ ({a₀,a₁,a₂} : Set ℂ)
    rw [show a₀ = V[t] rotation by simpa only [zero_add] using hX 0,
      show a₁ = V[t] (1 + rotation) from hX 1,show a₂ = V[t] (2 + rotation) from hX 2]
    exact h
  obtain ⟨_,hL,hR,hInside⟩ := actual_origin_fn_tile_contact_landed_sides B h01 h12 h0 h1 h2
  have hP (r : ℝ) : klein (B • axis r) ∈ interior T[t] ↔ r ∈ Ioo lo hi := by
    rw [hT]
    exact hInside r
  obtain ⟨ha,hb⟩ := actual_origin_fn_tile_contact_times_eq hab hI hA hB hP
  constructor
  · rw [ha]
    by_cases he : 0 < X 1
    · have hL' : klein (B • axis lo) ∈ openSegment ℝ a₀ a₁ := by
        simpa only [he,ite_true,a₀,a₁,lo,u,v] using hL
      change _ ∈ openSegment ℝ (V[t] k) (V[t] (k+1))
      have hk : k = 0+rotation := by simp only [k,he,ite_true]
      rw [hk,add_right_comm 0 rotation 1,zero_add 1,←hX 0,←hX 1]
      exact hL'
    · have hL' : klein (B • axis lo) ∈ openSegment ℝ a₁ a₂ := by
        simpa only [he,ite_false,a₁,a₂,lo,u,v] using hL
      have hk : k = 1+rotation := by simp only [k,he,ite_false]
      rw [hk,add_right_comm 1 rotation 1,show (1 : Fin 3)+1 = 2 from rfl,←hX 1,←hX 2]
      exact hL'
  · rw [hb,←hX 2,←hX 0,openSegment_symm]
    exact hR

end WP.V5.Brownian.BC
