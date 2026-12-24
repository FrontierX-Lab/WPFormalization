import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFoldedPrimitiveReadout

/-! Each original quotient side has an exact physical deck transition.
Translating both lifted sides leaves this transition unchanged. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Side" => ActualOriginQuotientDirectedSide S i
local notation "LiftSide" => ActualOriginLiftedDirectedSide S i

private abbrev finiteAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  OrbitSurface.area Γ univ ≠ ⊤

local notation "FiniteArea" => finiteAreaProp S

/-- The recorded deck translation of the actual mate, when the source
triangle is the original chosen quotient representative. -/
def actualOriginSideDeckTransition (hf : FiniteArea) (s : Side) : Γ :=
  (actualOriginLiftedSideMate S i hf ((s.1,1),s.2)).1.2

private theorem original_lifted_vertex_translate (t : Cell) (g d : Γ) (j : Fin 3) :
    actualOriginLiftedFanVertex S i (t,g*d) j =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ)))
        (actualOriginLiftedFanVertex S i (t,d) j) := by
  have hv := (actual_origin_lifted_fan_vertex_geometry S i (t,1)).1 j
  rw [actual_origin_lifted_base_vertex_eq] at hv
  have hDisk : actualOriginQuotientFanVertex S i t j ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hv.le
  rw [actual_origin_lifted_fan_vertex_eq_deck,actual_origin_lifted_fan_vertex_eq_deck,
    Subgroup.coe_mul,slKleinAction_mul_closed _ _ hDisk]

/-- Translating the original source lift by a deck element translates the
recorded opposite lift by that same element on the left. -/
theorem actual_origin_lifted_side_mate_deck_translate (hf : FiniteArea)
    (s : Side) (g : Γ) :
    let q := actualOriginQuotientSideMate S i hf s
    let d := actualOriginSideDeckTransition S i hf s
    actualOriginLiftedSideMate S i hf ((s.1,g),s.2) = ((q.1,g*d),q.2) := by
  intro q d
  let a : LiftSide := ((s.1,1),s.2)
  let b : LiftSide := actualOriginLiftedSideMate S i hf a
  have hb : b = ((q.1,d),q.2) := rfl
  have hOpp := actual_origin_lifted_side_mate_spec S i hf a
  change ActualOriginOppositeLiftedSides S i a b at hOpp
  rw [hb] at hOpp
  have hMove : ActualOriginOppositeLiftedSides S i ((s.1,g*1),s.2) ((q.1,g*d),q.2) := by
    change actualOriginLiftedFanVertex S i (q.1,g*d) q.2 =
        actualOriginLiftedFanVertex S i (s.1,g*1) (s.2+1) ∧
      actualOriginLiftedFanVertex S i (q.1,g*d) (q.2+1) =
        actualOriginLiftedFanVertex S i (s.1,g*1) s.2
    simp only [original_lifted_vertex_translate]
    exact ⟨congrArg _ hOpp.1,congrArg _ hOpp.2⟩
  rw [mul_one] at hMove
  exact (actual_origin_lifted_directed_side_mate_exists_unique S i hf _).unique
    (actual_origin_lifted_side_mate_spec S i hf _) hMove

/-- Reversing a physical side transition inverts its recorded deck element. -/
theorem actual_origin_side_deck_transition_inverse (hf : FiniteArea) (s : Side) :
    let q := actualOriginQuotientSideMate S i hf s
    actualOriginSideDeckTransition S i hf q = (actualOriginSideDeckTransition S i hf s)⁻¹ := by
  intro q
  let d := actualOriginSideDeckTransition S i hf s
  have hF : actualOriginLiftedSideMate S i hf ((s.1,1),s.2) = ((q.1,d),q.2) := rfl
  have hOpp := actual_origin_lifted_side_mate_spec S i hf ((s.1,1),s.2)
  rw [hF] at hOpp
  have hR : ActualOriginOppositeLiftedSides S i ((q.1,d),q.2) ((s.1,1),s.2) := ⟨
    hOpp.2.symm,hOpp.1.symm⟩
  have hM := (actual_origin_lifted_directed_side_mate_exists_unique S i hf _).unique
    (actual_origin_lifted_side_mate_spec S i hf ((q.1,d),q.2)) hR
  rw [actual_origin_lifted_side_mate_deck_translate] at hM
  have hD : d * actualOriginSideDeckTransition S i hf q = 1 :=
    congrArg (fun v : LiftSide => v.1.2) hM
  exact eq_inv_of_mul_eq_one_right hD

set_option maxHeartbeats 1100000 in
-- The lifted radial endpoints use the actual dependent retained cusp index.
/-- In the original quotient each radial face records its actual primitive
marked cusp generator, with inverse on the reverse radial face. -/
theorem actual_origin_folded_radial_deck_transitions (hf : FiniteArea)
    (h : ActualOriginGenericLabelledGeometry S) (t : ActualOriginNullFanCell S i) :
    let z : Cell := .inr t
    let f := S.atlas.generator (S.labels t.1)
    actualOriginSideDeckTransition S i hf (z,1) = f ∧
      actualOriginSideDeckTransition S i hf (z,2) = f⁻¹ := by
  intro z f
  let Q := S.atlas.scaling (S.labels t.1)
  let F := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (f : SL(2, ℝ)))
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  let v := actualOriginQuotientFanVertex S i z
  let x := t.2.val.1
  let y := t.2.val.2
  let a : LiftSide := ((z,1),1)
  let b : LiftSide := ((z,f),2)
  have hWidth : y = x+1 := actual_origin_retained_fan_pair_width_one S i h t
  have hQ := atlas_generator_signed_frame Γ S.atlas (S.labels t.1)
  have h01 : F (v 0) = v 1 := by
    change F (K (finiteKleinIdeal x)) = K (finiteKleinIdeal y)
    rw [hWidth]
    simpa only [zpow_one,Int.cast_one] using
      actual_retained_primitive_zpow_translates_ideal Q (f : SL(2, ℝ)) hQ (1 : ℤ) x
  have h22 : F (v 2) = v 2 :=
    WP.Geometry.HyperbolicDirichlet.framed_parabolic_klein_pole_fixed Q (f : SL(2, ℝ)) 1 hQ
  have hOpp : ActualOriginOppositeLiftedSides S i a b := by
    change actualOriginLiftedFanVertex S i (z,f) 2 = actualOriginLiftedFanVertex S i (z,1) 2 ∧
      actualOriginLiftedFanVertex S i (z,f) 0 = actualOriginLiftedFanVertex S i (z,1) 1
    exact ⟨(actual_origin_lifted_fan_vertex_eq_deck S i z f 2).trans
      (h22.trans (actual_origin_lifted_base_vertex_eq S i z 2).symm),
      (actual_origin_lifted_fan_vertex_eq_deck S i z f 0).trans
        (h01.trans (actual_origin_lifted_base_vertex_eq S i z 1).symm)⟩
  have hEq := (actual_origin_lifted_directed_side_mate_exists_unique S i hf a).unique
    (actual_origin_lifted_side_mate_spec S i hf a) hOpp
  have hForward : actualOriginSideDeckTransition S i hf (z,1) = f :=
    congrArg (fun s : LiftSide => s.1.2) hEq
  refine ⟨hForward,?_⟩
  have hReverse := actual_origin_side_deck_transition_inverse S i hf (z,1)
  simp only at hReverse
  have hm : actualOriginQuotientSideMate S i hf (z,1) = (z,2) :=
    (actual_origin_quotient_retained_radials_are_mutual_mates S i hf h t).1
  rwa [hm,hForward] at hReverse

end WP.V5.Brownian.BC
