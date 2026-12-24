import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanDegeneration
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginGenericSideRecognition
import Papers.WP.Proof.Geometry.ActualCuspBoundaryStabilizer

/-! The original exact fan valences characterize the geometric conditions
used by the cubic and width-one decoder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "P" => S.atlas.scaling (S.labels i)

/-- If original positive quotient centers have at most three true sites,
all original positive support faces in the full disk are cubic. -/
theorem actual_origin_cubic_contacts_of_quotient_valence
    (hVal : ∀ e : ActualOriginPositiveCenter S i, actualOriginPositiveFaceValence S i e ≤ 3) :
    let _ := S.discrete
    let _ := S.free
    ActualOriginCubicContacts Γ P := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  dsimp only [ActualOriginCubicContacts]
  intro w d hd hAll a b c ha hb hc hPos
  let T : Set ℂ := {a,b,c}
  let N (z : ℍ) := actualOriginNearestPoles Γ P z
  have hE : {u : ℂ | ‖u‖ = 1 ∧ originKleinBoundaryWeight Γ P u = originKleinSupportPlane w d u} =
      N w := by
    rw [actual_origin_positive_support_contacts_eq_nearest Γ P p hp hP w d hd hAll ⟨a,ha⟩]
    ext u
    constructor
    · rintro ⟨g,heg,hg⟩
      exact ⟨g,heg.symm,hg⟩
    · rintro ⟨g,heg,hg⟩
      exact ⟨g,heg.symm,hg⟩
  have hab : a ≠ b := by
    rintro rfl
    simp [orient,cross] at hPos
  have hac : a ≠ c := by
    rintro rfl
    rw [orient_self_left] at hPos
    exact lt_irrefl 0 hPos
  have hbc : b ≠ c := by
    rintro rfl
    rw [orient_self_right] at hPos
    exact lt_irrefl 0 hPos
  obtain ⟨u,hu,hU⟩ := hE ▸ ha
  obtain ⟨v,hv,hV⟩ := hE ▸ hb
  obtain ⟨x,hx,hX⟩ := hE ▸ hc
  have hThree : ActualOriginThreeNearest Γ P w :=
    ⟨u,v,x,hU,hV,hX,by simpa only [←hu,←hv] using hab,
      by simpa only [←hu,←hx] using hac,by simpa only [←hv,←hx] using hbc⟩
  let e : ActualOriginPositiveCenter S i := ⟨OrbitSurface.projection Γ w,w,hThree,rfl⟩
  let z := actualOriginPositiveCenterLift S i e
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp
    (actual_origin_positive_center_lift_spec S i e).2
  have hMove := actual_origin_nearest_poles_deck_transport Γ P g z
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))) '' N z = N (g • z) at hMove
  rw [hg] at hMove
  have hCard : (N w).ncard ≤ 3 := by
    rw [←hMove,Set.InjOn.ncard_image]
    · exact hVal e
    · apply (kleinAction_injOn_closedDisk _).mono
      intro q hq
      simpa only [mem_closedBall,dist_zero_right] using
        (actual_origin_nearest_pole_norm Γ P z q hq).le
  have hT : T.ncard = 3 := by
    have hNot : a ∉ ({b,c} : Set ℂ) := by simp [hab,hac]
    dsimp only [T]
    rw [Set.ncard_insert_of_notMem hNot,Set.ncard_pair hbc]
  have hSub : T ⊆ N w := by
    rintro q (rfl | rfl | rfl)
    · exact hE ▸ ha
    · exact hE ▸ hb
    · exact hE ▸ hc
  have hFin : (N w).Finite := (actual_origin_nearest_poles_finite Γ P p hp hP w).1.subset (by
    rintro q ⟨y,he,hy⟩
    exact ⟨y,he.symm,hy⟩)
  exact hE.trans (Set.eq_of_subset_of_ncard_le hSub (hT ▸ hCard) hFin).symm

/-- Retained actual periods with at most one site have the original
one-orbit contact condition in their true width-one atlas frames. -/
theorem actual_origin_retained_single_orbit_of_period_valence (j : {j : Fin n // j ≠ i})
    (hVal : actualOriginRetainedPeriodValence S i j ≤ 1) :
    let Q := S.atlas.scaling (S.labels j)
    let r := actualOriginRetainedSupportCoefficient S i j
    let E := actualOriginNullContactAbscissas Γ P Q r
    ∀ a ∈ E, ∀ b ∈ E, ∃ m : ℤ, b = a + (m : ℝ) := by
  let _ := S.discrete
  let _ := S.free
  let Q := S.atlas.scaling (S.labels j)
  let r := actualOriginRetainedSupportCoefficient S i j
  let p := S.atlas.generator (S.labels i)
  let f := S.atlas.generator (S.labels j)
  let E := actualOriginNullContactAbscissas Γ P Q r
  have hSpec := actual_origin_retained_support_coefficient_spec S i j
  have hm := hVal.antisymm (actual_origin_retained_period_valence_ge_one S i j)
  have hCard : (E ∩ Ico (0 : ℝ) 1).ncard = 1 := hm
  obtain ⟨u,hu⟩ := Set.ncard_eq_one.mp hCard
  have hUnique : ∃! x : ℝ, x ∈ E ∩ Ico (0 : ℝ) 1 :=
    ⟨u,by rw [hu]; exact Set.mem_singleton u,fun x hx => by rwa [hu,Set.mem_singleton_iff] at hx⟩
  exact (actual_origin_null_single_orbit_iff_unique_period_contact Γ P Q p f
    (atlas_generator_primitive Γ S.atlas (S.labels i))
    (atlas_generator_signed_frame Γ S.atlas (S.labels i))
    (atlas_generator_signed_frame Γ S.atlas (S.labels j)) r hSpec.2.2).mpr hUnique

private theorem finite_ideal_abscissa_injective : Function.Injective finiteKleinIdeal := by
  have hCoord (x : ℝ) : (finiteKleinIdeal x).re / (1-(finiteKleinIdeal x).im) = x := by
    simp only [finiteKleinIdeal]
    field_simp [show 1+x^2 ≠ 0 by positivity]
    ring
  intro a b h
  rw [←hCoord a,←hCoord b,h]

set_option maxHeartbeats 1100000 in
-- The same retained orbit is compared in the atlas frame and the original arbitrary cusp frame.
/-- If original retained periods have at most one contact, all original
width-one null supports have exactly a single orbit of positive contacts. -/
theorem actual_origin_single_null_orbit_of_quotient_valence
    (hVal : ∀ j : {j : Fin n // j ≠ i}, actualOriginRetainedPeriodValence S i j ≤ 1) :
    let _ := S.discrete
    let _ := S.free
    ActualOriginSingleNullOrbit Γ P := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  dsimp only [ActualOriginSingleNullOrbit]
  intro Q f r hf hQ hr hMaj a ha b hb
  let F (A : SL(2, ℝ)) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
  let E (A : SL(2, ℝ)) (t : ℝ) := actualOriginNullContactAbscissas Γ P A t
  obtain ⟨j,g,s,hji,hs,hS,hSNe,hPole,_,hContacts⟩ :=
    actual_origin_null_face_from_retained_label S i f Q r hf hQ hMaj ⟨a,ha⟩
  let j' : {j : Fin n // j ≠ i} := ⟨j,hji⟩
  let A := S.atlas.scaling (S.labels j)
  let B := (g : SL(2, ℝ)) * A
  let c := S.atlas.generator (S.labels j)
  let C := g*c*g⁻¹
  have hC : inFrame B (C : SL(2, ℝ)) = unipotent 1 ∨ inFrame B (C : SL(2, ℝ)) = -unipotent 1 := by
    have he : inFrame B (C : SL(2, ℝ)) = inFrame A (c : SL(2, ℝ)) := by
      simp only [inFrame,B,C,Subgroup.coe_mul,Subgroup.coe_inv]
      group
    rw [he]
    exact atlas_generator_signed_frame Γ S.atlas (S.labels j)
  have hPole' : F B Complex.I = F Q Complex.I := hPole
  have hMaj' : ∀ u : ℂ, ‖u‖ = 1 → originKleinBoundaryWeight Γ P u ≤
      r * (1 - (F B Complex.I * star u).re) := by
    intro u hu
    rw [hPole']
    exact hMaj u hu
  have hCoordQ := actual_origin_null_contact_set_eq_fan_vertices Γ P Q p hp hP r hr hMaj
  have hCoordB := actual_origin_null_contact_set_eq_fan_vertices Γ P B p hp hP r hr hMaj'
  have hImage : insert (F Q Complex.I) ((F Q ∘ finiteKleinIdeal) '' E Q r) =
      insert (F B Complex.I) ((F B ∘ finiteKleinIdeal) '' E B r) := by
    rw [←hCoordQ,←hCoordB]
    change {u : ℂ | ‖u‖ = 1 ∧
      originKleinBoundaryWeight Γ P u = r * (1 - (F Q Complex.I * star u).re)} =
      {u : ℂ | ‖u‖ = 1 ∧ originKleinBoundaryWeight Γ P u = r * (1 - (F B Complex.I * star u).re)}
    rw [hPole']
  have hAbsc (x : ℝ) (hx : x ∈ E Q r) : ∃ y ∈ E B r,
      F B (finiteKleinIdeal y) = F Q (finiteKleinIdeal x) := by
    have hMem : F Q (finiteKleinIdeal x) ∈
        insert (F B Complex.I) ((F B ∘ finiteKleinIdeal) '' E B r) :=
      hImage ▸ Set.mem_insert_of_mem _ ⟨x,hx,rfl⟩
    rcases hMem with he | hy
    · rw [hPole'] at he
      exact (finiteKleinIdeal_ne_infty x ((kleinAction_injOn_closedDisk _)
        (by simpa using (finiteKleinIdeal_norm x).le) (by simp) he)).elim
    · exact hy
  obtain ⟨u,hu,hU⟩ := hAbsc a ha
  obtain ⟨v,hv,hV⟩ := hAbsc b hb
  have hS' := actual_origin_retained_support_coefficient_spec S i j'
  have hCoeff : s = actualOriginRetainedSupportCoefficient S i j' :=
    actual_origin_null_support_coefficient_unique Γ P A p hp hP s _ hS hS'.2.1 hSNe hS'.2.2
  have hEq : E B r = E A (actualOriginRetainedSupportCoefficient S i j') := hCoeff ▸ hContacts
  have hu' : u ∈ E A (actualOriginRetainedSupportCoefficient S i j') := by rwa [←hEq]
  have hv' : v ∈ E A (actualOriginRetainedSupportCoefficient S i j') := by rwa [←hEq]
  obtain ⟨m,hm⟩ := actual_origin_retained_single_orbit_of_period_valence S i j' (hVal j')
    u hu' v hv'
  have hCFix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (C : SL(2, ℝ)))
      (F Q Complex.I) = F Q Complex.I := by
    rw [←hPole']
    rcases hC with h | h
    · exact WP.Geometry.HyperbolicDirichlet.framed_parabolic_klein_pole_fixed B (C : SL(2, ℝ)) 1
        (Or.inl h)
    · exact WP.Geometry.HyperbolicDirichlet.framed_parabolic_klein_pole_fixed B (C : SL(2, ℝ)) 1
        (Or.inr h)
  obtain ⟨l,hl⟩ := cusp_boundary_fix_is_power Γ f hf Q 1 one_ne_zero hQ C hCFix
  have hAction := actual_retained_primitive_zpow_translates_ideal B (C : SL(2, ℝ)) hC m u
  have hAction' := actual_retained_primitive_zpow_translates_ideal Q (f : SL(2, ℝ)) hQ (l*m) a
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((C : SL(2, ℝ)) ^ m))
    (F B (finiteKleinIdeal u)) = F B (finiteKleinIdeal (u+(m : ℝ))) at hAction
  have hPow : (C : SL(2, ℝ)) ^ m = (f : SL(2, ℝ)) ^ (l*m) := by
    rw [hl,Subgroup.coe_zpow,zpow_mul]
  rw [hPow,hU,←hm,hV,hAction'] at hAction
  refine ⟨l*m,?_⟩
  apply finite_ideal_abscissa_injective
  apply kleinAction_injOn_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    (by simpa using (finiteKleinIdeal_norm b).le)
    (by simpa using (finiteKleinIdeal_norm (a + ((l*m : ℤ) : ℝ))).le)
  exact hAction.symm

end WP.V5.Brownian.BC
