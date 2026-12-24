import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginProjectedRoofCover
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFinitePositiveFans

/-! Actual triangles indexed by the original positive point or retained cusp
of the complete physical quotient. -/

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

/-- One index per original three-contact center in the actual complete quotient. -/
abbrev ActualOriginPositiveCenter := ↥(π '' {w : ℍ | ActualOriginThreeNearest Γ P w})

/-- A physical lift of the actual positive center, chosen once per quotient point. -/
def actualOriginPositiveCenterLift (e : ActualOriginPositiveCenter S i) : ℍ := e.property.choose

/-- The chosen center has three genuine closest poles and the prescribed image. -/
theorem actual_origin_positive_center_lift_spec (e : ActualOriginPositiveCenter S i) :
    ActualOriginThreeNearest Γ P (actualOriginPositiveCenterLift S i e) ∧
    π (actualOriginPositiveCenterLift S i e) = e := e.property.choose_spec

private theorem actual_origin_positive_anchor_exists (e : ActualOriginPositiveCenter S i) :
    ∃ Q : SL(2, ℝ), kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I ∈
      actualOriginNearestPoles Γ P (actualOriginPositiveCenterLift S i e) := by
  obtain ⟨a,_,_,ha,_,_,_⟩ := (actual_origin_positive_center_lift_spec S i e).1
  let u := originKleinPole (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)))
  obtain ⟨Q,hQ⟩ := actual_klein_ideal_frame_exists u (originKleinPole_norm _)
  exact ⟨Q,a,hQ,ha⟩

/-- The chosen true nearest ideal anchor at an actual positive quotient center. -/
def actualOriginPositiveAnchor (e : ActualOriginPositiveCenter S i) : SL(2, ℝ) :=
  (actual_origin_positive_anchor_exists S i e).choose

/-- The positive fan anchor is a genuine original nearest contact. -/
theorem actual_origin_positive_anchor_mem (e : ActualOriginPositiveCenter S i) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (actualOriginPositiveAnchor S i e)) Complex.I ∈
      actualOriginNearestPoles Γ P (actualOriginPositiveCenterLift S i e) :=
  (actual_origin_positive_anchor_exists S i e).choose_spec

/-- A genuine positive quotient center together with one triangle in its fixed physical fan. -/
abbrev ActualOriginPositiveFanCell :=
  Σ e : ActualOriginPositiveCenter S i,
    ↥(actualOriginPositiveFanPairs (actualOriginPositiveAnchor S i e)
      (actualOriginNearestPoles Γ P (actualOriginPositiveCenterLift S i e)))

private theorem actual_origin_retained_label_support_exists (j : {j : Fin n // j ≠ i}) :
    let A := S.atlas.scaling (S.labels j)
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I
    ∃ r : ℝ, 0 < r ∧ (∀ u : ℂ, ‖u‖ = 1 →
      originKleinBoundaryWeight Γ P u ≤ r * (1 - (v * star u).re)) ∧
      (actualOriginNullContactAbscissas Γ P A r).Nonempty := by
  let _ := S.discrete
  let _ := S.free
  exact actual_retained_cusp_origin_null_support_exists Γ _ _ _ _
    (atlas_generator_primitive Γ S.atlas (S.labels i))
    (atlas_generator_signed_frame Γ S.atlas (S.labels i))
    (atlas_generator_signed_frame Γ S.atlas (S.labels j))
    (actual_labelled_retained_relative_entry_ne_zero S i j j.property.symm)

/-- The unique coefficient of the original supporting null plane of the retained cusp. -/
def actualOriginRetainedSupportCoefficient (j : {j : Fin n // j ≠ i}) : ℝ :=
  (actual_origin_retained_label_support_exists S i j).choose

/-- The original null support has positive coefficient and a true original positive contact. -/
theorem actual_origin_retained_support_coefficient_spec (j : {j : Fin n // j ≠ i}) :
    let A := S.atlas.scaling (S.labels j)
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I
    let r := actualOriginRetainedSupportCoefficient S i j
    0 < r ∧ (∀ u : ℂ, ‖u‖ = 1 →
      originKleinBoundaryWeight Γ P u ≤ r * (1 - (v * star u).re)) ∧
      (actualOriginNullContactAbscissas Γ P A r).Nonempty :=
  (actual_origin_retained_label_support_exists S i j).choose_spec

/-- A true retained cusp and its adjacent pair in the fixed physical period. -/
abbrev ActualOriginNullFanCell :=
  Σ j : {j : Fin n // j ≠ i},
    {ab : ℝ × ℝ // AdjacentKleinFanPair
      (actualOriginNullContactAbscissas Γ P (S.atlas.scaling (S.labels j))
        (actualOriginRetainedSupportCoefficient S i j)) ab.1 ab.2 ∧ ab.1 ∈ Ico 0 1}

/-- The two disjoint sources of true triangles in the actual finite quotient. -/
abbrev ActualOriginQuotientFanCell := ActualOriginPositiveFanCell S i ⊕ ActualOriginNullFanCell S i

/-- The original physical frame of an indexed quotient triangle. -/
def actualOriginQuotientFanFrame : ActualOriginQuotientFanCell S i → SL(2, ℝ)
  | .inl t => actualOriginPositiveAnchor S i t.1
  | .inr t => S.atlas.scaling (S.labels t.1)

/-- The finite corners in the original physical frame of an indexed quotient triangle. -/
def actualOriginQuotientFanPair : ActualOriginQuotientFanCell S i → ℝ × ℝ
  | .inl t => t.2
  | .inr t => t.2

/-- Each indexed physical quotient triangle has ordered and distinct corners. -/
theorem actual_origin_quotient_fan_pair_lt (t : ActualOriginQuotientFanCell S i) :
    (actualOriginQuotientFanPair S i t).1 < (actualOriginQuotientFanPair S i t).2 := by
  rcases t with t | t
  · exact t.2.property.1.2.2.1
  · exact t.2.property.1.2.2.1

/-- Both indexed families are finite, with no enumeration or finite encoding assumed. -/
theorem actual_origin_quotient_fan_cells_finite : Finite (ActualOriginQuotientFanCell S i) := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  let _ : Finite (ActualOriginPositiveCenter S i) :=
    (actual_labelled_three_nearest_quotient_finite S i).to_subtype
  let _ : ∀ (e : ActualOriginPositiveCenter S i),
      Finite ↥(actualOriginPositiveFanPairs (actualOriginPositiveAnchor S i e)
        (actualOriginNearestPoles Γ P (actualOriginPositiveCenterLift S i e))) := fun e => by
    apply Set.Finite.to_subtype
    apply actual_origin_positive_fan_pairs_finite
    exact (actual_origin_nearest_poles_finite Γ P p hp hP
      (actualOriginPositiveCenterLift S i e)).1.subset (by
        rintro u ⟨a,he,ha⟩
        exact ⟨a,he.symm,ha⟩)
  let _ : ∀ (j : {j : Fin n // j ≠ i}),
      Finite {ab : ℝ × ℝ // AdjacentKleinFanPair
        (actualOriginNullContactAbscissas Γ P (S.atlas.scaling (S.labels j))
          (actualOriginRetainedSupportCoefficient S i j)) ab.1 ab.2 ∧ ab.1 ∈ Ico 0 1} :=
    fun j => (actual_origin_null_fan_period_pairs Γ P (S.atlas.scaling (S.labels j)) p
      (S.atlas.generator (S.labels j)) hp hP (atlas_generator_signed_frame Γ S.atlas (S.labels j))
      _ (actual_origin_retained_support_coefficient_spec S i j).1).1.to_subtype
  infer_instance

set_option maxHeartbeats 1000000 in
-- The roof and deck transport are applied to the two concrete dependent index types.
/-- The finite physical family covers the whole actual quotient by its closed triangles. -/
theorem actual_origin_quotient_fan_closed_cover
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) (q : OrbitSurface Γ) :
    ∃ (t : ActualOriginQuotientFanCell S i) (z : ℍ), π z = q ∧
      klein z ∈ actualOriginFramedFanTriangle (actualOriginQuotientFanFrame S i t)
        (actualOriginQuotientFanPair S i t).1 (actualOriginQuotientFanPair S i t).2 := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  rcases actual_origin_positive_or_period_roof_quotient_cover S i hf z with
    ⟨w,hw,hFace⟩ | ⟨j,r,a,b,w,hji,hr,hMaj,hAdj,hPer,hTri,hProj⟩
  · let e : ActualOriginPositiveCenter S i := ⟨π w,w,hw,rfl⟩
    let w' := actualOriginPositiveCenterLift S i e
    let Q := actualOriginPositiveAnchor S i e
    have hLift := actual_origin_positive_center_lift_spec S i e
    have hProj : π w = π w' := hLift.2.symm
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ w w').mp hProj
    have hK : klein (g • z) ∈ actualOriginPositiveFace Γ P w' := by
      rw [←hg,←actual_origin_positive_face_deck_transport Γ P g w]
      exact ⟨klein z,hFace,kleinAction_klein _ _⟩
    obtain ⟨ab,hab,hTri⟩ := actual_origin_positive_face_anchored_fan_covers Γ P p hp hP
      w' hLift.1 Q (actual_origin_positive_anchor_mem S i e) (g • z) hK
    exact ⟨.inl ⟨e,ab,hab⟩,g • z,OrbitSurface.projection_smul Γ g z,hTri⟩
  · let j' : {j : Fin n // j ≠ i} := ⟨j,hji⟩
    let A := S.atlas.scaling (S.labels j)
    let s := actualOriginRetainedSupportCoefficient S i j'
    have hSp := actual_origin_retained_support_coefficient_spec S i j'
    have hEq : r = s := actual_origin_null_support_coefficient_unique Γ P A p hp hP r s
      hMaj hSp.2.1 ⟨a,hAdj.1⟩ hSp.2.2
    have hab : AdjacentKleinFanPair (actualOriginNullContactAbscissas Γ P A s) a b := hEq ▸ hAdj
    exact ⟨.inr ⟨j',(a,b),hab,hPer⟩,w,hProj,hTri⟩

end WP.V5.Brownian.BC
