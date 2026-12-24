import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginBCSideGauge
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOriginalLambdaTriples

/-! Every original side gluing is recovered by the literal BC arclength
reversal using the two physical cubic angle pairs or the folded leaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.SideDevelopment WP.V5.Brownian.BC.CyclicReroot

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Side" => ActualOriginQuotientDirectedSide S i

private abbrev finiteAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  OrbitSurface.area Γ univ ≠ ⊤

local notation "FiniteArea" => finiteAreaProp S

/-- The literal zero-gauge BC lambda triple of an original triangle in the
selected cyclic order. Folded triangles have constant relative lambdas. -/
def actualOriginRelativeBCSideLambdas (t : Cell) (k : Fin 3) : LambdaTriple :=
  match t with
  | .inl p => headLambdas (actualOriginPositiveCellAngles S i p k)
  | .inr _ => fun _ => 1

private theorem original_cyclic_rows_exist (t : Cell) (k : Fin 3) :
    ∃ X : Fin 3 → SL(2, ℝ), ActualOriginCyclicPhysicalRows S i t k X := by
  have h (l : Fin 3) : ∃ (S' : SL(2, ℝ)),
      originKleinPole S' = actualOriginQuotientFanVertex S i t (k+l) ∧
      ∃ (j : Fin n) (g : Γ), S' = actualOriginShapeCuspRow S i j g := by
    obtain ⟨j,g,hg⟩ := actual_origin_lifted_shape_cusp_row_exists S i (t,1) (k+l)
    rw [actual_origin_lifted_base_vertex_eq] at hg
    exact ⟨_,hg,j,g,rfl⟩
  exact ⟨fun l => (h l).choose,fun l => (h l).choose_spec⟩

private theorem original_cyclic_lambda_triple
    (h : ActualOriginGenericLabelledGeometry S) (t : Cell) (k : Fin 3)
    (X : Fin 3 → SL(2, ℝ)) (hX : ActualOriginCyclicPhysicalRows S i t k X) :
    ∃ d : ℝ, 0 < d ∧ ∀ j, actualOriginPhysicalSideLambdas X j =
      d * actualOriginRelativeBCSideLambdas S i t k j := by
  rcases t with t | t
  · exact actual_origin_cubic_BC_lambda_triple S i t k X hX
  · let Y (j : Fin 3) := X (j-k)
    have hY : ActualOriginCyclicPhysicalRows S i (.inr t) 0 Y := by
      intro j
      obtain ⟨ha,hb⟩ := hX (j-k)
      rw [add_comm k,sub_add_cancel] at ha
      exact ⟨by simpa only [zero_add] using ha,hb⟩
    obtain ⟨d,hd,hEq⟩ := actual_origin_folded_BC_lambda_triple S i h t Y hY
    refine ⟨d,hd,fun j => ?_⟩
    have hj := hEq (j+k)
    have he (l : Fin 3) : l+k-k = l := add_sub_cancel_right l k
    have he' : j+k+1-k = j+1 := by
      rw [add_right_comm,he]
    simp only [actualOriginPhysicalSideLambdas,Y,he,he'] at hj
    rw [actualOriginRelativeBCSideLambdas,mul_one]
    exact hj

private theorem orig_three_corners_distinct (t : Cell) :
    Function.Injective (actualOriginQuotientFanVertex S i t) := by
  let v := actualOriginQuotientFanVertex S i t
  have h := (actual_origin_lifted_fan_vertex_geometry S i (t,1)).2
  simp only [actual_origin_lifted_base_vertex_eq] at h
  change 0 < orient (v 0) (v 1) (v 2) at h
  have h01 : v 0 ≠ v 1 := by
    intro he
    rw [he] at h
    simp [orient,cross] at h
  have h02 : v 0 ≠ v 2 := by
    intro he
    rw [←he,orient_self_left] at h
    exact lt_irrefl _ h
  have h12 : v 1 ≠ v 2 := by
    intro he
    rw [←he,orient_self_right] at h
    exact lt_irrefl _ h
  intro a b he
  change v a = v b at he
  fin_cases a <;> fin_cases b
  · rfl
  · exact (h01 he).elim
  · exact (h02 he).elim
  · exact (h01 he.symm).elim
  · rfl
  · exact (h12 he).elim
  · exact (h02 he.symm).elim
  · exact (h12 he.symm).elim
  · rfl

private theorem original_cyclic_row_delta {t : Cell} {k : Fin 3} {X : Fin 3 → SL(2, ℝ)}
    (hX : ActualOriginCyclicPhysicalRows S i t k X) {a b : Fin 3} (h : a ≠ b) :
    originKleinPole (X a) ≠ originKleinPole (X b) := by
  rw [(hX a).1,(hX b).1]
  exact fun e => h (add_left_cancel (orig_three_corners_distinct S i t e))

private theorem original_relative_lambda_pos
    (h : ActualOriginGenericLabelledGeometry S) (t : Cell) (k : Fin 3) :
    ∀ j, 0 < actualOriginRelativeBCSideLambdas S i t k j := by
  obtain ⟨X,hX⟩ := original_cyclic_rows_exist S i t k
  obtain ⟨d,hd,hD⟩ := original_cyclic_lambda_triple S i h t k X hX
  intro j
  have hNe : j ≠ j+1 := fun e => (show (0 : Fin 3) ≠ 1 by decide)
    (add_left_cancel ((add_zero j).trans e))
  have hP := actual_origin_physical_lambda_pos (X j) (X (j+1))
    (original_cyclic_row_delta S i hX hNe)
  change 0 < actualOriginPhysicalSideLambdas X j at hP
  rw [hD] at hP
  exact pos_of_mul_pos_right hP hd.le

set_option maxHeartbeats 1400000 in
-- The paired cyclic row and quotient side indices refer to the same actual decorated cusp lifts.
/-- The true deck transition between any two original paired triangles is
computed by the BC reversal of their actual relative lambda centres. -/
theorem actual_origin_marked_transition_eq_BC_reversal (hf : FiniteArea)
    (h : ActualOriginGenericLabelledGeometry S) (s : Side) (k l : Fin 3) :
    let q := actualOriginQuotientSideMate S i hf s
    let d := actualOriginSideDeckTransition S i hf s
    let Q := actualOriginCyclicCornerFrame S i s.1 (s.2+1)
    let R := actualOriginCyclicCornerFrame S i q.1 (q.2+1)
    let L := actualOriginRelativeBCSideLambdas S i s.1 k
    let M := actualOriginRelativeBCSideLambdas S i q.1 l
    (QuotientGroup.mk (Q⁻¹ * (d : SL(2, ℝ)) * R) : PSL2) =
      reversal (sideCentre L (s.2-k) + sideCentre M (q.2-l)) := by
  intro q d Q R L M
  let j := s.2-k
  let m := q.2-l
  let u := actualOriginLiftedFanVertex S i (q.1,d)
  let v := actualOriginLiftedFanVertex S i (s.1,1)
  obtain ⟨X,hX⟩ := original_cyclic_rows_exist S i s.1 k
  obtain ⟨Y,hY⟩ := original_cyclic_rows_exist S i q.1 l
  obtain ⟨a,ha,hα⟩ := original_cyclic_lambda_triple S i h s.1 k X hX
  obtain ⟨b,hb,hβ⟩ := original_cyclic_lambda_triple S i h q.1 l Y hY
  let Z (w : Fin 3) := Y w * (d : SL(2, ℝ))⁻¹
  have hK (r : Fin 3) : k+(j+r) = s.2+r := by
    rw [←add_assoc,add_comm k j]
    congr 1
    exact sub_add_cancel s.2 k
  have hL' (r : Fin 3) : l+(m+r) = q.2+r := by
    rw [←add_assoc,add_comm l m]
    congr 1
    exact sub_add_cancel q.2 l
  have hRowX (r : Fin 3) : originKleinPole (X (j+r)) = v (s.2+r) := by
    change originKleinPole (X (j+r)) = actualOriginLiftedFanVertex S i (s.1,1) (s.2+r)
    rw [actual_origin_lifted_base_vertex_eq,←hK]
    exact (hX (j+r)).1
  have hRowZ (r : Fin 3) : originKleinPole (Z (m+r)) = u (q.2+r) := by
    change originKleinPole (Y (m+r) * (d : SL(2, ℝ))⁻¹) =
      actualOriginLiftedFanVertex S i (q.1,d) (q.2+r)
    rw [originKleinPole_precompose,(hY (m+r)).1,hL',actual_origin_lifted_fan_vertex_eq_deck]
  have hAtlas (w : Fin 3) : ∃ (c : Fin n) (g : Γ), Z w = actualOriginShapeCuspRow S i c g := by
    obtain ⟨c,g,hg⟩ := (hY w).2
    exact ⟨c,d*g,by simp only [Z,hg,actual_origin_shape_cusp_row_deck]⟩
  have hPair : ActualOriginOppositeLiftedSides S i ((s.1,1),s.2) ((q.1,d),q.2) :=
    actual_origin_lifted_side_mate_spec S i hf ((s.1,1),s.2)
  have hSameA : originKleinPole (X j) = originKleinPole (Z (m+1)) := by
    rw [show originKleinPole (X j) = v s.2 by simpa only [add_zero] using hRowX 0,hRowZ]
    exact hPair.2.symm
  have hSameB : originKleinPole (X (j+1)) = originKleinPole (Z m) := by
    rw [show originKleinPole (Z m) = u q.2 by simpa only [add_zero] using hRowZ 0,hRowX]
    exact hPair.1.symm
  have hShared (r w : Fin 3) (he : originKleinPole (X r) = originKleinPole (Z w))
      (A : SL(2, ℝ)) : actualOriginPhysicalLambda (X r) A =
        actualOriginPhysicalLambda (Z w) A := by
    obtain ⟨r',g,hg⟩ := (hX r).2
    obtain ⟨w',f,hf'⟩ := hAtlas w
    rw [hg,hf'] at he ⊢
    exact actual_origin_shape_lambda_eq_of_shared_cusp S i r' w' g f he A
  have hAC : originKleinPole (X j) ≠ originKleinPole (X (j+2)) :=
    original_cyclic_row_delta S i hX (fun e =>
      (show (0 : Fin 3) ≠ 2 by decide) (add_left_cancel ((add_zero j).trans e)))
  have hBC : originKleinPole (X (j+1)) ≠ originKleinPole (X (j+2)) :=
    original_cyclic_row_delta S i hX (fun e => (show (1 : Fin 3) ≠ 2 by decide) (add_left_cancel e))
  have hZNe {r w : Fin 3} (hw : r ≠ w) : originKleinPole (Z r) ≠ originKleinPole (Z w) := by
    let K := Matrix.SpecialLinearGroup.mapGL ℝ (d : SL(2, ℝ))
    have hInv (j' : Fin 3) : kleinAction K⁻¹ (originKleinPole (Z j')) = originKleinPole (Y j') := by
      dsimp only [Z]
      rw [originKleinPole_precompose]
      exact kleinAction_inv_closedDisk K (by
        rw [mem_closedBall,dist_zero_right,originKleinPole_norm])
    intro e
    exact original_cyclic_row_delta S i hY hw
      ((hInv r).symm.trans ((congrArg (kleinAction K⁻¹) e).trans (hInv w)))
  have hBD : originKleinPole (X (j+1)) ≠ originKleinPole (Z (m+2)) := by
    rw [hSameB]
    exact hZNe (fun e =>
      (show (0 : Fin 3) ≠ 2 by decide) (add_left_cancel ((add_zero m).trans e)))
  have hAD : originKleinPole (X j) ≠ originKleinPole (Z (m+2)) := by
    rw [hSameA]
    exact hZNe (fun e => (show (1 : Fin 3) ≠ 2 by decide) (add_left_cancel e))
  have turn0 (r : Fin 3) : r+2+1 = r := by rw [add_assoc]; simp
  have turn2 (r : Fin 3) : r+1+1 = r+2 := by rw [add_assoc]; rfl
  have hA : actualOriginPhysicalLambda (X j) (X (j+2)) = a * L (j+2) := by
    simpa only [actualOriginPhysicalSideLambdas,turn0,actual_origin_physical_lambda_comm] using
      hα (j+2)
  have hB : actualOriginPhysicalLambda (X (j+1)) (X (j+2)) = a * L (j+1) := by
    simpa only [actualOriginPhysicalSideLambdas,turn2] using hα (j+1)
  have hC : actualOriginPhysicalLambda (X (j+1)) (Z (m+2)) = b * M (m+2) := by
    rw [hShared (j+1) m hSameB]
    simp only [Z,actual_origin_physical_lambda_right_frame]
    simpa only [actualOriginPhysicalSideLambdas,turn0,actual_origin_physical_lambda_comm] using
      hβ (m+2)
  have hD : actualOriginPhysicalLambda (X j) (Z (m+2)) = b * M (m+1) := by
    rw [hShared j (m+1) hSameA]
    simp only [Z,actual_origin_physical_lambda_right_frame]
    simpa only [actualOriginPhysicalSideLambdas,turn2] using hβ (m+1)
  have hS := actual_origin_physical_psl_side_shear S i hf s (X j) (X (j+1)) (X (j+2)) (Z (m+2))
    (by simpa only [add_zero] using hRowX 0) (hRowX 1) (hRowX 2) (hRowZ 2)
  have hCrossover := actual_origin_BC_reversal_of_physical_lambdas _ _ _ _ hAC hBC hBD hAD
    L M (original_relative_lambda_pos S i h s.1 k) (original_relative_lambda_pos S i h q.1 l)
    j m a b ha hb hA hB hC hD
  exact hS.trans (congrArg (fun x : SL(2, ℝ) => (QuotientGroup.mk x : PSL2)) hCrossover)

end WP.V5.Brownian.BC
