import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullFanPeriodGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalPositiveFan
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinIdealFrame

/-! One true anchor and a finite family of genuine consecutive fan cells
for each original positive face of the complete quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Local.BorderedWP.TraceCoordinates

namespace WP.V5.Brownian.BC

/-- The ideal corners of the actual positive nearest polygon. -/
def actualOriginNearestPoles (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (z : ℍ) : Set ℂ :=
  {u | ∃ a : Γ, u = originKleinPole (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))) ∧
    ActualOriginNearest Γ P z a}

/-- Actual nearest poles always lie on the physical ideal circle. -/
theorem actual_origin_nearest_pole_norm (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ))
    (w : ℍ) (u : ℂ) (hu : u ∈ actualOriginNearestPoles Γ P w) : ‖u‖ = 1 := by
  obtain ⟨a,rfl,_⟩ := hu
  exact originKleinPole_norm _

/-- Fan cells whose anchor and both other corners are actual positive contacts. -/
def actualOriginPositiveFanPairs (Q : SL(2, ℝ)) (C : Set ℂ) : Set (ℝ × ℝ) :=
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  {ab | AdjacentKleinFanPair (actualOriginPositiveFanAbscissas Q C) ab.1 ab.2 ∧
    K (finiteKleinIdeal ab.1) ∈ C ∧ K (finiteKleinIdeal ab.2) ∈ C ∧ K Complex.I ∈ C}

/-- The original positive fan has finitely many cells. -/
theorem actual_origin_positive_fan_pairs_finite (Q : SL(2, ℝ)) (C : Set ℂ) (hC : C.Finite) :
    (actualOriginPositiveFanPairs Q C).Finite := by
  let E := actualOriginPositiveFanAbscissas Q C
  have hE : E.Finite := ((hC.image _).subset sdiff_subset).image _
  apply (hE.prod hE).subset
  intro ab hab
  exact ⟨hab.1.1,hab.1.2.1⟩

/-- Every indexed positive triangle is contained in its original positive
polygon, with all three corners among its genuine contacts. -/
theorem actual_origin_positive_fan_cell_subset (Q : SL(2, ℝ)) (C : Set ℂ) (a b : ℝ)
    (hPair : (a, b) ∈ actualOriginPositiveFanPairs Q C) :
    actualOriginFramedFanTriangle Q a b ⊆ convexHull ℝ C := by
  apply convexHull_mono
  intro u hu
  rcases hu with rfl | rfl | rfl
  · exact hPair.2.1
  · exact hPair.2.2.1
  · exact hPair.2.2.2

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual pole set of a nondegenerate positive polygon is covered by a
single anchored fan, including all physical finite points on its diagonals. -/
theorem actual_origin_positive_face_anchored_fan_covers (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (w : ℍ) (hw : ActualOriginThreeNearest Γ P w) (Q : SL(2, ℝ))
    (hAnchor : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I ∈
      actualOriginNearestPoles Γ P w) (z : ℍ) (hz : klein z ∈ actualOriginPositiveFace Γ P w) :
    ∃ ab ∈ actualOriginPositiveFanPairs Q (actualOriginNearestPoles Γ P w),
      klein z ∈ actualOriginFramedFanTriangle Q ab.1 ab.2 := by
  let C := actualOriginNearestPoles Γ P w
  let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
  have hC : C.Finite := by
    apply (actual_origin_nearest_poles_finite Γ P p hp hP w).1.subset
    rintro u ⟨a,hu,ha⟩
    exact ⟨a,hu.symm,ha⟩
  rcases actual_origin_positive_contact_polygon_fan C hC
      (actual_origin_nearest_pole_norm Γ P w) Q hAnchor (klein z) (klein_norm_lt_one z) hz with
    ⟨u,hu,hNe,hTwo,_⟩ | ⟨a,b,hAdj,ha,hb,_,hTri,_⟩
  · exfalso
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := hw
    have hA : originKleinPole (M a) = u ∨ originKleinPole (M a) = v := by
      have hIn : originKleinPole (M a) ∈ C := ⟨a,rfl,ha⟩
      rwa [hTwo] at hIn
    have hB : originKleinPole (M b) = u ∨ originKleinPole (M b) = v := by
      have hIn : originKleinPole (M b) ∈ C := ⟨b,rfl,hb⟩
      rwa [hTwo] at hIn
    have hC' : originKleinPole (M c) = u ∨ originKleinPole (M c) = v := by
      have hIn : originKleinPole (M c) ∈ C := ⟨c,rfl,hc⟩
      rwa [hTwo] at hIn
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC' with hC' | hC' <;>
      first | exact hab (hA.trans hB.symm) | exact hac (hA.trans hC'.symm)
            | exact hbc (hB.trans hC'.symm)
  · exact ⟨(a,b),⟨hAdj,ha,hb,hAnchor⟩,hTri⟩

end WP.V5.Brownian.BC
