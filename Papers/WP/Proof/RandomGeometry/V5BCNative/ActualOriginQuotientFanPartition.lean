import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFiniteQuotientFans
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullTriangleProjection

/-! The indexed fan of the original complete quotient is geometrically disjoint
on its open cells, including every original noncubic positive polygon. -/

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

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "P" => S.atlas.scaling (S.labels i)
local notation "π" => OrbitSurface.projection S.lift.group

/-- The lifted open region of an indexed triangle of the actual quotient fan. -/
def actualOriginQuotientFanInterior (t : ActualOriginQuotientFanCell S i) : Set ℍ :=
  {z | klein z ∈ interior (actualOriginFramedFanTriangle (actualOriginQuotientFanFrame S i t)
    (actualOriginQuotientFanPair S i t).1 (actualOriginQuotientFanPair S i t).2)}

private theorem actual_origin_positive_cell_interior_subset
    (e : ActualOriginPositiveFanCell S i) :
    actualOriginQuotientFanInterior S i (.inl e) ⊆
      {z : ℍ | klein z ∈ interior (actualOriginPositiveFace Γ P
        (actualOriginPositiveCenterLift S i e.1))} := fun _ hz =>
  interior_mono (actual_origin_positive_fan_cell_subset _ _ _ _ e.2.property) hz

/-- Each original fan triangle is embedded on its interior in the actual quotient. -/
theorem actual_origin_quotient_fan_interior_projection_injective
    (t : ActualOriginQuotientFanCell S i) :
    InjOn π (actualOriginQuotientFanInterior S i t) := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  rcases t with t | t
  · exact (actual_origin_positive_face_interior_projects_injectively Γ P p hp hP _).mono
      (actual_origin_positive_cell_interior_subset S i t)
  · let j := t.1
    let A := S.atlas.scaling (S.labels j)
    let f := S.atlas.generator (S.labels j)
    let r := actualOriginRetainedSupportCoefficient S i j
    have hSpec := actual_origin_retained_support_coefficient_spec S i j
    have hAdj := t.2.property.1
    exact actual_origin_null_fan_triangle_interior_projects_injectively Γ P A p f hp
      (atlas_generator_primitive Γ S.atlas (S.labels j)) hP
      (atlas_generator_signed_frame Γ S.atlas (S.labels j)) r _ _
      hSpec.1 hAdj.2.2.1 hAdj.1 hAdj.2.1 hAdj.2.2.2 hSpec.2.1

private theorem framed_fan_triangle_interiors_disjoint (Q : SL(2, ℝ)) (E : Set ℝ)
    (a b c d : ℝ) (hab : AdjacentKleinFanPair E a b) (hcd : AdjacentKleinFanPair E c d)
    (hne : a ≠ c ∨ b ≠ d) :
    Disjoint (actualOriginNullTriangleInterior Q a b) (actualOriginNullTriangleInterior Q c d) := by
  unfold actualOriginNullTriangleInterior
  rw [actual_origin_moebius_ideal_triangle_interior Q a b hab.2.2.1,
    actual_origin_moebius_ideal_triangle_interior Q c d hcd.2.2.1,
    ←actual_origin_framed_ideal_triangle_interior a b hab.2.2.1,
    ←actual_origin_framed_ideal_triangle_interior c d hcd.2.2.1]
  have hAct : Function.Injective (fun z : ℍ => Q • z) := MulAction.injective Q
  apply (Set.disjoint_image_iff hAct).2
  exact (finite_ideal_contact_fan_interiors_disjoint E a b c d hab hcd hne).preimage klein

set_option maxHeartbeats 1300000 in
-- Each of the three physical overlaps uses its exact deck classification.
/-- Distinct indexed fan interiors have disjoint images in the same complete quotient. -/
theorem actual_origin_quotient_fan_projected_interiors_pairwise :
    Pairwise (fun t u : ActualOriginQuotientFanCell S i => Disjoint
      (π '' actualOriginQuotientFanInterior S i t)
      (π '' actualOriginQuotientFanInterior S i u)) := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  have hMixed (e : ActualOriginPositiveFanCell S i) (t : ActualOriginNullFanCell S i) :
      Disjoint (π '' actualOriginQuotientFanInterior S i (.inl e))
        (π '' actualOriginQuotientFanInterior S i (.inr t)) := by
    let j := t.1
    let A := S.atlas.scaling (S.labels j)
    let r := actualOriginRetainedSupportCoefficient S i j
    have hSpec := actual_origin_retained_support_coefficient_spec S i j
    have hAdj := t.2.property.1
    have hDis := actual_origin_positive_face_projected_interior_disjoint_null_triangle Γ P A p hp hP
      (actualOriginPositiveCenterLift S i e.1) r _ _ hSpec.1 hAdj.1 hAdj.2.1 hSpec.2.1
    exact hDis.mono (image_mono (actual_origin_positive_cell_interior_subset S i e))
      (image_mono fun z hz => by
        change klein z ∈ interior (actualOriginFramedFanTriangle A _ _) at hz
        change klein z ∈ actualOriginFramedFanTriangle A _ _
        exact interior_subset hz)
  intro t u htu
  rcases t with t | t <;> rcases u with u | u
  · rcases t with ⟨e,t⟩
    rcases u with ⟨f,u⟩
    by_cases hef : e = f
    · subst f
      let w := actualOriginPositiveCenterLift S i e
      let Q := actualOriginPositiveAnchor S i e
      let E := actualOriginPositiveFanAbscissas Q (actualOriginNearestPoles Γ P w)
      have hne : t.val.1 ≠ u.val.1 ∨ t.val.2 ≠ u.val.2 := by
        by_contra! he
        exact htu (by rw [show t = u from Subtype.ext (Prod.ext he.1 he.2)])
      have hDis := framed_fan_triangle_interiors_disjoint Q E _ _ _ _
        t.property.1 u.property.1 hne
      apply Set.disjoint_left.mpr
      rintro _ ⟨z,hz,rfl⟩ ⟨z',hz',he⟩
      have hInj := actual_origin_positive_face_interior_projects_injectively Γ P p hp hP w
      have hEq := hInj (actual_origin_positive_cell_interior_subset S i ⟨e,t⟩ hz)
        (actual_origin_positive_cell_interior_subset S i ⟨e,u⟩ hz') he.symm
      exact hDis.le_bot ⟨hz,hEq.symm ▸ hz'⟩
    · have hDifferent (g : Γ) : g • actualOriginPositiveCenterLift S i e ≠
          actualOriginPositiveCenterLift S i f := by
        intro hg
        apply hef
        apply Subtype.ext
        rw [←(actual_origin_positive_center_lift_spec S i e).2,
          ←(actual_origin_positive_center_lift_spec S i f).2,←hg,OrbitSurface.projection_smul]
      have hDis := actual_origin_positive_face_projected_interiors_disjoint Γ P p hp hP
        _ _ hDifferent
      exact hDis.mono
        (image_mono (actual_origin_positive_cell_interior_subset S i ⟨e,t⟩))
        (image_mono (actual_origin_positive_cell_interior_subset S i ⟨f,u⟩))
  · exact hMixed t u
  · exact (hMixed u t).symm
  · rcases t with ⟨j,t⟩
    rcases u with ⟨k,u⟩
    by_cases hjk : j = k
    · subst k
      let A := S.atlas.scaling (S.labels j)
      let f := S.atlas.generator (S.labels j)
      let r := actualOriginRetainedSupportCoefficient S i j
      have hSpec := actual_origin_retained_support_coefficient_spec S i j
      have ht := t.property.1
      have hu := u.property.1
      apply Set.disjoint_left.mpr
      rintro _ ⟨z,hz,rfl⟩ ⟨z',hz',he⟩
      have hPair := actual_origin_projected_null_period_collision_same_pair Γ P A p f
        hp (atlas_generator_primitive Γ S.atlas (S.labels j)) hP
        (atlas_generator_signed_frame Γ S.atlas (S.labels j)) _ _ _ _ _ hSpec.1
        ht.2.2.1 hu.2.2.1 t.property.2 u.property.2 hSpec.2.1
        ht.1 ht.2.1 hu.1 hu.2.1 ht.2.2.2 hu.2.2.2 z hz z' hz' he.symm
      exact htu (by rw [show t = u from Subtype.ext hPair])
    · have hSpec := actual_origin_retained_support_coefficient_spec S i j
      have hSpec' := actual_origin_retained_support_coefficient_spec S i k
      have ht := t.property.1
      have hu := u.property.1
      exact actual_origin_projected_null_triangle_interiors_disjoint_of_distinct_labels S i j k
        (fun h => hjk (Subtype.ext h)) _ _ _ _ _ _ hSpec.1 hSpec.2.1 hSpec'.2.1
        ht.1 ht.2.1 hu.1 hu.2.1

end WP.V5.Brownian.BC
