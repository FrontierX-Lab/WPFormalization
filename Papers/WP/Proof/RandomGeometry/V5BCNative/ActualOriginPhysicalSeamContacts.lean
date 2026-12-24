import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRootedCubicCharts
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginGenericSideRecognition
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalSeamFrames

/-! Opposite positive perturbations of the same finite WP side use
the same two closest sites. Cubic nondegeneracy rules out the third
site of one tile on the other tile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "P" => S.atlas.scaling (S.labels i)
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Pos" => ActualOriginPositiveFanCell S i

/-- The cubic criterion gives all actual nearest poles, including at an
arbitrary lift of a positive tile. -/
theorem actual_origin_nearest_poles_eq_of_oriented_triple
    (h : let _ := S.discrete; let _ := S.free; ActualOriginCubicContacts Γ P) (z : ℍ) (a b c : ℂ)
    (ha : a ∈ actualOriginNearestPoles Γ P z)
    (hb : b ∈ actualOriginNearestPoles Γ P z)
    (hc : c ∈ actualOriginNearestPoles Γ P z) (hABC : 0 < orient a b c) :
    actualOriginNearestPoles Γ P z = {a,b,c} := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  let W := originKleinBoundaryWeight Γ P
  obtain ⟨u,hd,hMaj,hContact⟩ :=
    actual_origin_boundary_support_at_every_point Γ P p hp hP z
  let d := 1 / ((P⁻¹ * ((u⁻¹ : Γ) : SL(2, ℝ))) • z).im
  let D := {q : ℂ | ‖q‖ = 1 ∧ W q = originKleinSupportPlane z d q}
  have hDN : D = actualOriginNearestPoles Γ P z := by
    change {q : ℂ | ‖q‖ = 1 ∧ W q = originKleinSupportPlane z d q} = _
    rw [actual_origin_positive_support_contacts_eq_nearest Γ P p hp hP z d hd hMaj
      ⟨_,originKleinPole_norm _,hContact⟩]
    ext q
    constructor
    · rintro ⟨w,hw,hw'⟩
      exact ⟨w,hw.symm,hw'⟩
    · rintro ⟨w,hw,hw'⟩
      exact ⟨w,hw.symm,hw'⟩
  have hCub : ActualOriginCubicContacts Γ P := h
  have ha' : a ∈ D := hDN.symm ▸ ha
  have hb' : b ∈ D := hDN.symm ▸ hb
  have hc' : c ∈ D := hDN.symm ▸ hc
  have he : D = {a,b,c} := hCub z d hd hMaj a b c ha' hb' hc' hABC
  exact hDN.symm.trans he

/-- At the physical center of the translated positive cell, each
lifted corner is an actual nearest origin site. -/
theorem actual_origin_lifted_positive_nearest_pole (t : Pos) (g : Γ) (j : Fin 3) :
    actualOriginLiftedFanVertex S i ((.inl t : Cell),g) j ∈
      actualOriginNearestPoles Γ P (g • actualOriginPositiveCenterLift S i t.1) := by
  have hV (j : Fin 3) :
      actualOriginQuotientFanVertex S i (.inl t) j ∈
        actualOriginNearestPoles Γ P (actualOriginPositiveCenterLift S i t.1) := by
    have hm := t.2.property.2
    fin_cases j
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2
  rw [actual_origin_lifted_fan_vertex_eq_deck]
  exact (actual_origin_nearest_poles_deck_transport Γ P g _).le ⟨_,hV j,rfl⟩

private theorem actual_origin_lifted_positive_cyclic_orientation (t : Pos) (g : Γ) (j : Fin 3) :
    let v := actualOriginLiftedFanVertex S i ((.inl t : Cell),g)
    0 < orient (v j) (v (j+1)) (v (j+2)) := by
  intro v
  have hv := (actual_origin_lifted_fan_vertex_geometry S i ((.inl t : Cell),g)).2
  fin_cases j
  · exact hv
  · exact (orient_cyclic (v 0) (v 1) (v 2)) ▸ hv
  · exact (orient_cyclic (v 2) (v 0) (v 1)).symm ▸ hv

/-- The side-mate data gives genuine closest-site inequalities in the
same lift. In particular the third parent corner has a strict height
gap at the child center. -/
theorem actual_origin_opposite_positive_contacts
    (h : let _ := S.discrete; let _ := S.free; ActualOriginCubicContacts Γ P)
    (t u : Pos) (g k : Γ) (j l : Fin 3)
    (hOpp : ActualOriginOppositeLiftedSides S i (((.inl t : Cell), g), j)
      (((.inl u : Cell), k), l)) :
    let z := g • actualOriginPositiveCenterLift S i t.1
    let w := k • actualOriginPositiveCenterLift S i u.1
    let V := actualOriginLiftedFanVertex S i ((.inl t : Cell),g)
    let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
    ∃ a b c : Γ, originKleinPole (M a) = V j ∧ originKleinPole (M b) = V (j+1) ∧
      originKleinPole (M c) = V (j+2) ∧
      ActualOriginNearest Γ P z a ∧ ActualOriginNearest Γ P z b ∧ ActualOriginNearest Γ P z c ∧
      ActualOriginNearest Γ P w a ∧ ActualOriginNearest Γ P w b ∧
      1 / (M a • w).im < 1 / (M c • w).im := by
  intro z w V M
  let U := actualOriginLiftedFanVertex S i ((.inl u : Cell),k)
  have hOppA : U l = V (j+1) := hOpp.1
  have hOppB : U (l+1) = V j := hOpp.2
  obtain ⟨a,ha,hZa⟩ := actual_origin_lifted_positive_nearest_pole S i t g j
  obtain ⟨b,hb,hZb⟩ := actual_origin_lifted_positive_nearest_pole S i t g (j+1)
  obtain ⟨c,hc,hZc⟩ := actual_origin_lifted_positive_nearest_pole S i t g (j+2)
  have hNear_of_pole {q : ℂ} {d : Γ} (hd : q = originKleinPole (M d))
      (hq : q ∈ actualOriginNearestPoles Γ P w) : ActualOriginNearest Γ P w d := by
    let _ := S.discrete
    let _ := S.free
    let p := S.atlas.generator (S.labels i)
    have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
    have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
    obtain ⟨e,he,hE⟩ := hq
    have hPol : originKleinPole (M e) = originKleinPole (M d) := he.symm.trans hd
    intro b
    have hDec := originKleinDeckDecoration_eq_of_same_pole Γ P p hp hP e d hPol
    have hFrame : 1 / (M e • w).im = 1 / (M d • w).im := by
      rw [origin_horocycle_inverse_height_klein,origin_horocycle_inverse_height_klein,hPol,hDec]
    change 1 / (M d • w).im ≤ 1 / (M b • w).im
    rw [←hFrame]
    exact hE b
  have hUa : V j ∈ actualOriginNearestPoles Γ P w := by
    rw [←hOppB]
    exact actual_origin_lifted_positive_nearest_pole S i u k (l+1)
  have hUb : V (j+1) ∈ actualOriginNearestPoles Γ P w := by
    rw [←hOppA]
    exact actual_origin_lifted_positive_nearest_pole S i u k l
  have hWa := hNear_of_pole ha hUa
  have hWb := hNear_of_pole hb hUb
  have hC : V (j+2) ∉ actualOriginNearestPoles Γ P w := by
    have hU (p : Fin 3) := actual_origin_lifted_positive_nearest_pole S i u k p
    have hUC : 0 < orient (U l) (U (l+1)) (U (l+2)) :=
      actual_origin_lifted_positive_cyclic_orientation S i u k l
    have hVC : 0 < orient (V j) (V (j+1)) (V (j+2)) :=
      actual_origin_lifted_positive_cyclic_orientation S i t g j
    rw [actual_origin_nearest_poles_eq_of_oriented_triple S i h w
      (U l) (U (l+1)) (U (l+2)) (hU l) (hU (l+1)) (hU (l+2)) hUC]
    rw [hOppA,hOppB] at hUC ⊢
    intro hc'
    rcases hc' with hc' | hc' | hc'
    · change V (j+2) = V (j+1) at hc'
      rw [hc',orient_self_right] at hVC
      exact (lt_irrefl 0 hVC).elim
    · change V (j+2) = V j at hc'
      rw [hc',orient_self_left] at hVC
      exact (lt_irrefl 0 hVC).elim
    · change V (j+2) = U (l+2) at hc'
      rw [←hc',orient_reverse] at hUC
      change 0 < -orient (V j) (V (j+1)) (V (j+2)) at hUC
      linarith only [hVC,hUC]
  refine ⟨a,b,c,ha.symm,hb.symm,hc.symm,hZa,hZb,hZc,hWa,hWb,?_⟩
  refine lt_of_le_of_ne (hWa c) ?_
  intro he
  apply hC
  refine ⟨c,hc,fun d => ?_⟩
  change 1 / (M c • w).im ≤ 1 / (M d • w).im
  rw [←he]
  exact hWa d

end WP.V5.Brownian.BC
