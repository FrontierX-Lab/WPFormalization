import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLiftedPairingCocycle
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDeckShearWords

/-! The original cyclic side frames record the actual marked transition
by the physical shear of the four surrounding corners. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP.TraceCoordinates

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Side" => ActualOriginQuotientDirectedSide S i

private abbrev finiteAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  OrbitSurface.area Γ univ ≠ ⊤

local notation "FiniteArea" => finiteAreaProp S

private abbrev sourceSideFrame (s : Side) : SL(2, ℝ) :=
  actualOriginCyclicCornerFrame S i s.1 (s.2+1)

private theorem original_side_frame (s : Side) (g : Γ) :
    let u := actualOriginLiftedFanVertex S i (s.1,g)
    ActualOriginIdealTripleFrame ((g : SL(2, ℝ)) * sourceSideFrame S i s)
      (u s.2) (u (s.2+1)) (u (s.2+2)) := by
  intro u
  have turn2 (j : Fin 3) : j+1+1 = j+2 := by rw [add_assoc]; rfl
  have turn0 (j : Fin 3) : j+1+2 = j := by rw [add_assoc]; simp
  have h := actual_origin_cyclic_corner_frame_spec S i s.1 (s.2+1)
  simp only at h
  rw [turn2,turn0] at h
  unfold ActualOriginIdealTripleFrame
  refine ⟨?_,?_,?_⟩
  · rw [slKleinAction_mul_closed _ _ (by simp)]
    rw [h.2.2]
    exact (actual_origin_lifted_fan_vertex_eq_deck S i s.1 g s.2).symm
  · rw [slKleinAction_mul_closed _ _ (by simpa using (finiteKleinIdeal_norm 0).le)]
    rw [h.1]
    exact (actual_origin_lifted_fan_vertex_eq_deck S i s.1 g (s.2+1)).symm
  · rw [slKleinAction_mul_closed _ _ (by simpa using (finiteKleinIdeal_norm 1).le)]
    rw [h.2.1]
    exact (actual_origin_lifted_fan_vertex_eq_deck S i s.1 g (s.2+2)).symm

private theorem original_lifted_cyclic_orientation (t : ActualOriginLiftedFanCell S i) (j : Fin 3) :
    let v := actualOriginLiftedFanVertex S i t
    0 < orient (v j) (v (j+1)) (v (j+2)) := by
  intro v
  have h := (actual_origin_lifted_fan_vertex_geometry S i t).2
  fin_cases j
  · exact h
  · change 0 < orient (v 1) (v 2) (v 0)
    rwa [←orient_cyclic (v 0) (v 1) (v 2)]
  · change 0 < orient (v 2) (v 0) (v 1)
    rwa [orient_cyclic (v 2) (v 0) (v 1)]

set_option maxHeartbeats 1000000 in
-- Both complete ideal triples follow the dependent original ordered side indices.
/-- The marked deck transition of each original physical side between its
two true oriented frames is the corresponding determinant shear in PSL. -/
theorem actual_origin_physical_psl_side_shear (hf : FiniteArea) (s : Side)
    (A B C D : SL(2, ℝ)) :
    let q := actualOriginQuotientSideMate S i hf s
    let d := actualOriginSideDeckTransition S i hf s
    let v := actualOriginLiftedFanVertex S i (s.1,1)
    let u := actualOriginLiftedFanVertex S i (q.1,d)
    originKleinPole A = v s.2 →
    originKleinPole B = v (s.2+1) →
    originKleinPole C = v (s.2+2) →
    originKleinPole D = u (q.2+2) →
    let Q := actualOriginCyclicCornerFrame S i s.1 (s.2+1)
    let R := actualOriginCyclicCornerFrame S i q.1 (q.2+1)
    (QuotientGroup.mk (Q⁻¹ * (d : SL(2, ℝ)) * R) : PSL2) =
      QuotientGroup.mk (actualOriginShearTransition (actualOriginPhysicalShear A B C D)) := by
  intro q d v u hA hB hC hD Q R
  have hs : actualOriginLiftedSideMate S i hf ((s.1,1),s.2) = ((q.1,d),q.2) := rfl
  have hOpp := actual_origin_lifted_side_mate_spec S i hf ((s.1,1),s.2)
  rw [hs] at hOpp
  have hu₀ : u q.2 = v (s.2+1) := hOpp.1
  have hu₁ : u (q.2+1) = v s.2 := hOpp.2
  have hOri : 0 < orient (originKleinPole B) (originKleinPole A) (originKleinPole D) := by
    rw [hB,hA,hD,←hu₀,←hu₁]
    exact original_lifted_cyclic_orientation S i (q.1,d) q.2
  have hQ : ActualOriginIdealTripleFrame Q (v s.2) (v (s.2+1)) (v (s.2+2)) := by
    simpa only [Subgroup.coe_one,one_mul] using original_side_frame S i s (1 : Γ)
  let T := actualOriginShearTransition (actualOriginPhysicalShear A B C D)
  have hStep := actual_origin_opposite_ideal_frame_eq_physical_shear Q A B C D hOri
    (hQ.1.trans hA.symm) (hQ.2.1.trans hB.symm) (hQ.2.2.trans hC.symm)
  have hR : ActualOriginIdealTripleFrame ((d : SL(2, ℝ))*R)
      (u q.2) (u (q.2+1)) (u (q.2+2)) := original_side_frame S i q d
  have hEq := actual_origin_ideal_three_point_frame_unique (Q*T) ((d : SL(2, ℝ))*R)
    (hStep.1.trans (hB.trans (hu₀.symm.trans hR.1.symm)))
    (hStep.2.1.trans (hA.trans (hu₁.symm.trans hR.2.1.symm)))
    (hStep.2.2.trans (hD.trans hR.2.2.symm))
  have hP : (QuotientGroup.mk ((d : SL(2, ℝ))*R) : PSL2) = QuotientGroup.mk (Q*T) := by
    rcases hEq with h | h
    · rw [h]
    · rw [h,projective_class_neg_eq]
  rw [mul_assoc,QuotientGroup.mk_mul,hP,QuotientGroup.mk_mul,QuotientGroup.mk_inv,
    inv_mul_cancel_left]

end WP.V5.Brownian.BC
