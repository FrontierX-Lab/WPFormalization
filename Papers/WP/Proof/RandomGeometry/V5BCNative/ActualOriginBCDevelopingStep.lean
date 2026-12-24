import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOriginalBCReversal

/-! In the incoming physical charts, each actual marked transition has the
exact step matrix of the original BC developing atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.SideDevelopment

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

/-- The chart of the next physical corner in the cyclic order is the
previous chart composed with the fixed physical turn, in PSL. -/
theorem actual_origin_cyclic_corner_frame_next (t : Cell) (k : Fin 3) :
    let Q := actualOriginCyclicCornerFrame S i t k
    let R := actualOriginCyclicCornerFrame S i t (k+1)
    (QuotientGroup.mk Q : PSL2) * QuotientGroup.mk actualOriginIdealCyclicTurn =
      QuotientGroup.mk R := by
  intro Q R
  let T := actualOriginIdealCyclicTurn
  let v := actualOriginQuotientFanVertex S i t
  have turn2 (j : Fin 3) : j+1+1 = j+2 := by rw [add_assoc]; rfl
  have turn0 (j : Fin 3) : j+1+2 = j := by rw [add_assoc]; simp
  have hQ := actual_origin_cyclic_corner_frame_spec S i t k
  have hR := actual_origin_cyclic_corner_frame_spec S i t (k+1)
  simp only at hQ hR
  rw [turn2,turn0] at hR
  have hT := actual_origin_ideal_cyclic_turn_vertices
  let A := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (Q*T))
  let B := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ R)
  have hI : A Complex.I = B Complex.I := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (Q*T)) Complex.I = B Complex.I
    rw [slKleinAction_mul_closed _ _ (by simp),hT.1,hQ.1]
    exact hR.2.2.symm
  have h0 : A (finiteKleinIdeal 0) = B (finiteKleinIdeal 0) := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (Q*T)) (finiteKleinIdeal 0) =
      B (finiteKleinIdeal 0)
    rw [slKleinAction_mul_closed _ _ (by simpa using (finiteKleinIdeal_norm 0).le),hT.2.1,hQ.2.1]
    exact hR.1.symm
  have h1 : A (finiteKleinIdeal 1) = B (finiteKleinIdeal 1) := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (Q*T)) (finiteKleinIdeal 1) =
      B (finiteKleinIdeal 1)
    rw [slKleinAction_mul_closed _ _ (by simpa using (finiteKleinIdeal_norm 1).le),hT.2.2,hQ.2.2]
    exact hR.2.1.symm
  rw [←QuotientGroup.mk_mul]
  rcases actual_origin_ideal_three_point_frame_unique (Q*T) R hI h0 h1 with h | h
  · rw [h]
  · rw [h,projective_class_neg_eq]

/-- Moving an original triangle's chart to any of its BC sides gives
the corresponding cyclic physical frame in PSL. -/
theorem actual_origin_cyclic_corner_frame_BC_side (t : Cell) (k j : Fin 3) :
    let F (a : Fin 3) := (QuotientGroup.mk (actualOriginCyclicCornerFrame S i t a) : PSL2)
    F k * sideFrame j = F (k+j+1) := by
  intro F
  let T := (QuotientGroup.mk actualOriginIdealCyclicTurn : PSL2)
  have hNext (c : Fin 3) : F c * T = F (c+1) := actual_origin_cyclic_corner_frame_next S i t c
  have hPow (l : Fin 3) : sideFrame l = T ^ (l.val+1) := by
    rw [actual_origin_BC_side_frame_eq_physical_turn]
    exact map_pow (QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))) _ _
  fin_cases j
  · change F k * sideFrame 0 = F (k+0+1)
    rw [hPow,Fin.val_zero,zero_add,pow_one,add_zero]
    exact hNext k
  · change F k * sideFrame 1 = F (k+1+1)
    rw [hPow,Fin.val_one,pow_succ,pow_one,←mul_assoc,hNext,hNext]
  · change F k * sideFrame 2 = F (k+2+1)
    have e : k+2+1 = k := by rw [add_assoc]; simp
    rw [e]
    have hId : sideFrame 2 = 1 := by simp [sideFrame,sideFrameSL]
    rw [hId,mul_one]

set_option maxHeartbeats 1100000 in
-- The actual BC matrix uses the dependent incoming chart on both paired physical triangles.
/-- The original marked transition between incoming frames is the exact
ordinary matrix used by the finite BC developing atlas. -/
theorem actual_origin_physical_developing_step (hf : FiniteArea)
    (h : ActualOriginGenericLabelledGeometry S) (s : Side) (k l : Fin 3) :
    let q := actualOriginQuotientSideMate S i hf s
    let d := actualOriginSideDeckTransition S i hf s
    let Q := actualOriginCyclicCornerFrame S i s.1 k
    let R := actualOriginCyclicCornerFrame S i q.1 l
    let L := actualOriginRelativeBCSideLambdas S i s.1 k
    let M := actualOriginRelativeBCSideLambdas S i q.1 l
    let j := s.2-k
    let m := q.2-l
    (QuotientGroup.mk (Q⁻¹ * (d : SL(2, ℝ)) * R) : PSL2) =
      sideFrame j * reversal (sideCentre L j + sideCentre M m) * (sideFrame m)⁻¹ := by
  intro q d Q R L M j m
  let A := actualOriginCyclicCornerFrame S i s.1 (s.2+1)
  let B := actualOriginCyclicCornerFrame S i q.1 (q.2+1)
  let p (U : SL(2, ℝ)) := (QuotientGroup.mk U : PSL2)
  have ha : k+j+1 = s.2+1 := by
    dsimp only [j]
    rw [add_comm k,sub_add_cancel]
  have hb : l+m+1 = q.2+1 := by
    dsimp only [m]
    rw [add_comm l,sub_add_cancel]
  have hQ := actual_origin_cyclic_corner_frame_BC_side S i s.1 k j
  have hR := actual_origin_cyclic_corner_frame_BC_side S i q.1 l m
  simp only at hQ hR
  rw [ha] at hQ
  rw [hb] at hR
  change p Q * sideFrame j = p A at hQ
  change p R * sideFrame m = p B at hR
  have hMark := actual_origin_marked_transition_eq_BC_reversal S i hf h s k l
  change p (A⁻¹ * (d : SL(2, ℝ)) * B) = reversal (sideCentre L j + sideCentre M m) at hMark
  unfold p at hMark
  rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv] at hMark ⊢
  change (p A)⁻¹ * p (d : SL(2, ℝ)) * p B =
    reversal (sideCentre L j + sideCentre M m) at hMark
  rw [←hQ,←hR] at hMark
  change (p Q)⁻¹ * p (d : SL(2, ℝ)) * p R = _
  rw [←hMark]
  group

end WP.V5.Brownian.BC
