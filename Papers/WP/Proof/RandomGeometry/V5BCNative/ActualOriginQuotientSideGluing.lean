import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLiftedFanPairing

/-! The complete orbit surface is exactly the gluing of the finite original
ideal fan along its opposed physical sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "π" => OrbitSurface.projection S.lift.group

/-- The genuine lifted vertices are ideal and in their physical cyclic order. -/
theorem actual_origin_lifted_fan_vertex_geometry (t : ActualOriginLiftedFanCell S i) :
    let v := actualOriginLiftedFanVertex S i t
    (∀ k, ‖v k‖ = 1) ∧ 0 < orient (v 0) (v 1) (v 2) := by
  let Q := actualOriginLiftedFanFrame S i t
  let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let ab := actualOriginQuotientFanPair S i t.1
  constructor
  · intro k
    fin_cases k
    · exact (kleinAction_norm_one_iff G (finiteKleinIdeal_norm ab.1).le).mpr
        (finiteKleinIdeal_norm _)
    · exact (kleinAction_norm_one_iff G (finiteKleinIdeal_norm ab.2).le).mpr
        (finiteKleinIdeal_norm _)
    · exact (kleinAction_norm_one_iff G (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  · change 0 < orient (kleinAction G (finiteKleinIdeal ab.1))
      (kleinAction G (finiteKleinIdeal ab.2)) (kleinAction G Complex.I)
    have he := (kleinAction_orient_sign_closed G _ _ Complex.I
      (finiteKleinIdeal_norm ab.1).le (finiteKleinIdeal_norm ab.2).le (by simp)).1
    rw [show G.val.det = 1 from Q.det_coe,one_pow,one_mul] at he
    apply he.mpr
    rw [orient_finiteIdeal_pair_infty]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr (actual_origin_quotient_fan_pair_lt S i t.1)))
      (by positivity)

/-- Distinct true lifted triangles meet at finite points only along
oppositely oriented physical sides with their exact ideal endpoints. -/
theorem actual_origin_lifted_fan_contact_is_paired_side
    (t u : ActualOriginLiftedFanCell S i) (hTU : t ≠ u) (q : ℂ) (hq : ‖q‖ < 1)
    (ht : q ∈ actualOriginLiftedFanTriangle S i t) (hu : q ∈ actualOriginLiftedFanTriangle S i u) :
    ∃ a b c d : ℂ, 0 < orient a b c ∧ 0 < orient b a d ∧ q ∈ openSegment ℝ a b ∧
      actualOriginLiftedFanTriangle S i t = convexHull ℝ ({a,b,c} : Set ℂ) ∧
      actualOriginLiftedFanTriangle S i u = convexHull ℝ ({b,a,d} : Set ℂ) := by
  let a := actualOriginLiftedFanVertex S i t
  let b := actualOriginLiftedFanVertex S i u
  have hA := actual_origin_lifted_fan_vertex_geometry S i t
  have hB := actual_origin_lifted_fan_vertex_geometry S i u
  exact physical_ideal_triangle_contact_is_paired_side (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) q
    (hA.1 0) (hA.1 1) (hA.1 2) (hB.1 0) (hB.1 1) (hB.1 2) hA.2 hB.2 hq ht hu
    (actual_origin_lifted_fan_interiors_pairwise S i hTU)

private theorem actual_origin_lifted_fan_triangle_identity (t : ActualOriginQuotientFanCell S i) :
    actualOriginLiftedFanTriangle S i (t,1) =
      convexHull ℝ (range (actualOriginQuotientFanVertex S i t)) := by
  rw [←actual_origin_quotient_fan_triangle_eq_hull S i t]
  simp only [actualOriginLiftedFanTriangle,actualOriginLiftedFanFrame,Subgroup.coe_one,one_mul]

/-- Disjoint copies of the original quotient triangles with their physical
sides included and the ideal cusp points at infinity. -/
abbrev ActualOriginClosedFanPoint := Σ t : ActualOriginQuotientFanCell S i,
  {z : ℍ // klein z ∈ actualOriginLiftedFanTriangle S i (t,1)}

/-- The original orbit image of a point of the finite closed fan. -/
def actualOriginClosedFanProjection (x : ActualOriginClosedFanPoint S i) : OrbitSurface Γ := π x.2

/-- Two physical triangle copies are identified along actual paired sides
by the indicated deck map. -/
def ActualOriginFanSideIdentified (x y : ActualOriginClosedFanPoint S i) : Prop :=
  x = y ∨ ∃ (g : Γ) (a b c d : ℂ), g • (x.2 : ℍ) = (y.2 : ℍ) ∧
    0 < orient a b c ∧ 0 < orient b a d ∧ klein (y.2 : ℍ) ∈ openSegment ℝ a b ∧
    actualOriginLiftedFanTriangle S i (x.1,g) = convexHull ℝ ({a,b,c} : Set ℂ) ∧
    actualOriginLiftedFanTriangle S i (y.1,1) = convexHull ℝ ({b,a,d} : Set ℂ)

/-- The exact side identifications are all and only the identifications
of the original complete orbit surface. -/
theorem actual_origin_fan_side_identified_iff_projection_eq
    (x y : ActualOriginClosedFanPoint S i) :
    ActualOriginFanSideIdentified S i x y ↔
      actualOriginClosedFanProjection S i x = actualOriginClosedFanProjection S i y := by
  constructor
  · rintro (rfl | ⟨g,_,_,_,_,hG,_⟩)
    · rfl
    · exact (OrbitSurface.projection_eq_iff Γ _ _).mpr ⟨g,hG⟩
  · intro he
    obtain ⟨g,hG⟩ := (OrbitSurface.projection_eq_iff Γ (x.2 : ℍ) (y.2 : ℍ)).mp he
    by_cases hCell : (x.1,g) = (y.1,1)
    · left
      rcases x with ⟨t,⟨x,hx⟩⟩
      rcases y with ⟨u,⟨y,hy⟩⟩
      obtain ⟨he,hg⟩ := Prod.mk.inj hCell
      change t = u at he
      subst u
      subst g
      have hxy : x = y := by simpa using hG
      subst y
      rfl
    · right
      have hX : klein (x.2 : ℍ) ∈ convexHull ℝ (range (actualOriginQuotientFanVertex S i x.1)) :=
        (actual_origin_lifted_fan_triangle_identity S i x.1) ▸ x.2.property
      have hY : (y.2 : ℍ) ∈ g • {w : ℍ | klein w ∈
          convexHull ℝ (range (actualOriginQuotientFanVertex S i x.1))} := ⟨x.2,hX,hG⟩
      rw [←actual_origin_lifted_fan_closed_eq_smul S i (x.1,g)] at hY
      obtain ⟨a,b,c,d,hA,hB,hSeg,hTa,hTb⟩ := actual_origin_lifted_fan_contact_is_paired_side
        S i (x.1,g) (y.1,1) hCell _ (klein_norm_lt_one y.2) hY y.2.property
      exact ⟨g,a,b,c,d,hG,hA,hB,hSeg,hTa,hTb⟩

/-- The finite physical gluing relation assembled from the original paired sides. -/
def actualOriginFanSideGluing : Setoid (ActualOriginClosedFanPoint S i) where
  r := ActualOriginFanSideIdentified S i
  iseqv := by
    let E := actual_origin_fan_side_identified_iff_projection_eq S i
    exact ⟨fun x => (E x x).mpr rfl,fun h => (E _ _).mpr (((E _ _).mp h).symm),
      fun h k => (E _ _).mpr (((E _ _).mp h).trans ((E _ _).mp k))⟩

/-- The complete original surface is the exact finite physical side gluing. -/
def actualOriginFanSideQuotientEquiv
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) :
    Quotient (actualOriginFanSideGluing S i) ≃ OrbitSurface Γ :=
  Equiv.ofBijective (Quotient.lift (actualOriginClosedFanProjection S i)
    (fun x y => (actual_origin_fan_side_identified_iff_projection_eq S i x y).mp)) (by
    constructor
    · intro x y
      induction x, y using Quotient.inductionOn₂ with
      | _ x y =>
        intro he
        exact Quotient.sound ((actual_origin_fan_side_identified_iff_projection_eq S i x y).mpr he)
    · intro q
      obtain ⟨t,z,hz,hT⟩ := actual_origin_quotient_fan_closed_cover S i hf q
      have hZ : klein z ∈ actualOriginLiftedFanTriangle S i (t,1) := by
        rw [actual_origin_lifted_fan_triangle_identity,←actual_origin_quotient_fan_triangle_eq_hull]
        exact hT
      exact ⟨Quotient.mk _ ⟨t,z,hZ⟩,hz⟩)

end WP.V5.Brownian.BC
