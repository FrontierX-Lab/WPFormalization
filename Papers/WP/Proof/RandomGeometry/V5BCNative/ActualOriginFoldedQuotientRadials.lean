import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginGenericValence
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOrientedSideInvolution

/-! The two genuine radial sides at an original generic retained cusp are
identified by its primitive width-one motion, leaving one physical base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group

set_option maxHeartbeats 1400000 in
-- Both transported ideal endpoints reduce through the original dependent cusp index.
private theorem actual_origin_primitive_retained_radial_pair
    (h : ActualOriginGenericLabelledGeometry S) (t : ActualOriginNullFanCell S i) :
    let z : ActualOriginQuotientFanCell S i := .inr t
    let f := S.atlas.generator (S.labels t.1)
    ActualOriginOppositeLiftedSides S i ((z,1),1) ((z,f),2) := by
  intro z
  let j := t.1
  let Q := S.atlas.scaling (S.labels j)
  let f := S.atlas.generator (S.labels j)
  let F := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (f : SL(2, ℝ)))
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  let v := actualOriginQuotientFanVertex S i z
  let x := t.2.val.1
  let y := t.2.val.2
  have hWidth : y = x+1 := actual_origin_retained_fan_pair_width_one S i h t
  have hQ := atlas_generator_signed_frame Γ S.atlas (S.labels j)
  have h01 : F (v 0) = v 1 := by
    change F (K (finiteKleinIdeal x)) = K (finiteKleinIdeal y)
    rw [hWidth]
    simpa only [zpow_one,Int.cast_one] using
      actual_retained_primitive_zpow_translates_ideal Q (f : SL(2, ℝ)) hQ (1 : ℤ) x
  have h22 : F (v 2) = v 2 := by
    exact WP.Geometry.HyperbolicDirichlet.framed_parabolic_klein_pole_fixed Q (f : SL(2, ℝ)) 1 hQ
  change actualOriginLiftedFanVertex S i (z,f) 2 = actualOriginLiftedFanVertex S i (z,1) 2 ∧
    actualOriginLiftedFanVertex S i (z,f) 0 = actualOriginLiftedFanVertex S i (z,1) 1
  constructor
  · exact (actual_origin_lifted_fan_vertex_eq_deck S i z f 2).trans
      (h22.trans (actual_origin_lifted_base_vertex_eq S i z 2).symm)
  · exact (actual_origin_lifted_fan_vertex_eq_deck S i z f 0).trans
      (h01.trans (actual_origin_lifted_base_vertex_eq S i z 1).symm)

/-- In the true finite quotient, both radial sides of a generic retained
triangle are mated to each other by its original primitive period. -/
theorem actual_origin_quotient_retained_radials_are_mutual_mates
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (h : ActualOriginGenericLabelledGeometry S) (t : ActualOriginNullFanCell S i) :
    let z : ActualOriginQuotientFanCell S i := .inr t
    actualOriginQuotientSideMate S i hf (z,1) = (z,2) ∧
      actualOriginQuotientSideMate S i hf (z,2) = (z,1) := by
  intro z
  let f := S.atlas.generator (S.labels t.1)
  have h12 : actualOriginQuotientSideMate S i hf (z,1) = (z,2) :=
    actual_origin_quotient_side_mate_eq_of_opposite S i hf ((z,1),1) ((z,f),2)
      (actual_origin_primitive_retained_radial_pair S i h t)
  refine ⟨h12,?_⟩
  exact (congrArg (actualOriginQuotientSideMate S i hf) h12.symm).trans
    (actual_origin_quotient_side_mate_involutive S i hf (z,1))

end WP.V5.Brownian.BC
