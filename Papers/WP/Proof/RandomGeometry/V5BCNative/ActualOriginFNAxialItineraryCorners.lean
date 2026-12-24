import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialItineraryBoundary
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialSelectedSides
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialPeriodReturn

/-! The actual ordered axial itinerary transports both marked ideal
corners across every neighbor contact and its closing deck period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Tile" => ActualOriginLiftedFanCell S i
local notation "V[" t "]" => actualOriginLiftedFanVertex S i t
local notation "T[" t "]" => actualOriginLiftedFanTriangle S i t

private theorem lifted_fan_corner_deck_mul (γ : Γ) (t : Tile) (j : Fin 3) :
    V[(t.1,γ*t.2)] j = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) (V[t] j) := by
  have hN := (actual_origin_lifted_fan_vertex_geometry S i (t.1,1)).1 j
  rw [actual_origin_lifted_base_vertex_eq] at hN
  have hw : actualOriginQuotientFanVertex S i t.1 j ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hN.le
  rcases t with ⟨u,g⟩
  rw [actual_origin_lifted_fan_vertex_eq_deck S i u (γ*g) j,
    actual_origin_lifted_fan_vertex_eq_deck S i u g j,Subgroup.coe_mul,
    slKleinAction_mul_closed _ _ hw]

set_option maxHeartbeats 1400000 in
-- The period uses the dependent original boundary and exact cyclic corner indices.
/-- Both ordered endpoints of every internal contact are identical in the
original lift. The last pair is the actual primitive cuff translate of
the initial pair. All these corner identifications follow from the true
itinerary and the finite pole readouts, including the closing pairing. -/
theorem actual_origin_fn_axial_itinerary_shared_corners
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    {N : ℕ} (p : Fin (N + 2) → ℝ) (t : Fin (N + 1) → Tile)
    (hMono : StrictMono p)
    (hPeriod : p (Fin.last (N + 1)) = p 0 + translationLength (γ : SL(2, ℝ)))
    (hIn : ∀ j : Fin (N + 1), ∀ r ∈ Ioo (p j.castSucc) (p j.succ),
      klein (conjugator (γ : SL(2, ℝ)) hγ • axis r) ∈ interior T[t j])
    (hStep : ∀ j : Fin N, ActualOriginLiftedFanStep S i (t j.castSucc) (t j.succ))
    (hClose : ActualOriginLiftedFanStep S i (t (Fin.last N)) ((t 0).1,γ*(t 0).2))
    (ρ : Fin (N + 1) → Fin 3) (X : Fin (N + 1) → Fin 3 → ℝ)
    (hX : ∀ j k, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (conjugator
      (γ : SL(2, ℝ)) hγ)) (finiteKleinIdeal (X j k)) = V[t j] (k+ρ j))
    (h01 : ∀ j, X j 0 < X j 1) (h12 : ∀ j, X j 1 < X j 2)
    (h0 : ∀ j, X j 0 < 0) (h1 : ∀ j, X j 1 ≠ 0) (h2 : ∀ j, 0 < X j 2) :
    let U (j : Fin (N + 1)) : Fin 3 := (if 0 < X j 1 then 0 else 1) + ρ j
    let W (j : Fin (N + 1)) : Fin 3 := 2+ρ j
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
    (∀ j : Fin N, V[t j.castSucc] (W j.castSucc+1) = V[t j.succ] (U j.succ) ∧
      V[t j.castSucc] (W j.castSucc) = V[t j.succ] (U j.succ+1)) ∧
    (V[t (Fin.last N)] (W (Fin.last N)+1) = K (V[t 0] (U 0)) ∧
      V[t (Fin.last N)] (W (Fin.last N)) = K (V[t 0] (U 0+1))) := by
  intro U W K
  let B := conjugator (γ : SL(2, ℝ)) hγ
  have hBound := actual_origin_fn_axial_itinerary_contact_boundary S i γ hγ p t hMono
    hPeriod hIn hStep hClose
  have hSides (j : Fin (N+1)) :
      klein (B • axis (p j.castSucc)) ∈ openSegment ℝ (V[t j] (U j)) (V[t j] (U j+1)) ∧
      klein (B • axis (p j.succ)) ∈ openSegment ℝ (V[t j] (W j)) (V[t j] (W j+1)) := by
    have h := actual_origin_fn_axial_selected_lifted_sides S i B (t j) (ρ j) (X j)
      (hX j) (h01 j) (h12 j) (h0 j) (h1 j) (h2 j) _ _
      (hMono (show j.castSucc < j.succ by simp [Fin.lt_def])) (hIn j) (hBound j).1 (hBound j).2
    have he : W j + 1 = 0 + ρ j := by
      change 2 + ρ j + 1 = _
      rw [add_right_comm 2 (ρ j) 1]
      rfl
    rw [he]
    exact h
  constructor
  · intro j
    let a := j.castSucc
    let b := j.succ
    let q := klein (B • axis (p a.succ))
    have he : b.castSucc = a.succ := Fin.ext rfl
    have hT := actual_origin_lifted_fan_cyclic_geometry S i (t a) (W a)
    have hU := actual_origin_lifted_fan_cyclic_geometry S i (t b) (U b)
    have hQ : q ∈ openSegment ℝ (V[t b] (U b)) (V[t b] (U b+1)) := by
      have h := (hSides b).1
      rwa [he] at h
    have hh := actual_origin_fn_crossed_lifted_sides_have_opposite_endpoints S i (t a) (t b)
      (hStep j).1 _ _ _ _ _ _ q (klein_norm_lt_one _) hT.2 hU.2 hT.1 hU.1
      (hSides a).2 hQ
    exact ⟨hh.2,hh.1⟩
  · let a := Fin.last N
    let b : Tile := ((t 0).1,γ*(t 0).2)
    let s : ActualOriginLiftedDirectedSide S i := (t 0,U 0)
    let q := klein (B • axis (p a.succ))
    have ha : p a.succ = p 0 + translationLength (γ : SL(2, ℝ)) := hPeriod
    have hFirst : ActualOriginAxialSideCrosses S i B s (p 0) := (hSides 0).1
    have hShift := (actual_origin_axial_crossing_deck_period S i γ hγ s (p 0)).mp hFirst
    have hQ : q ∈ openSegment ℝ (V[b] (U 0)) (V[b] (U 0+1)) := by
      dsimp only [q]
      rw [ha]
      exact hShift
    have hT := actual_origin_lifted_fan_cyclic_geometry S i (t a) (W a)
    have hU := actual_origin_lifted_fan_cyclic_geometry S i b (U 0)
    obtain ⟨hA,hB⟩ := actual_origin_fn_crossed_lifted_sides_have_opposite_endpoints S i
      (t a) b hClose.1 _ _ _ _ _ _ q (klein_norm_lt_one _) hT.2 hU.2 hT.1 hU.1 (hSides a).2 hQ
    exact ⟨hB.trans (lifted_fan_corner_deck_mul S i γ (t 0) (U 0)),
      hA.trans (lifted_fan_corner_deck_mul S i γ (t 0) (U 0+1))⟩

end WP.V5.Brownian.BC
