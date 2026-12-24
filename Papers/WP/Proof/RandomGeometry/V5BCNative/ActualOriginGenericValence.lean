import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginWPGenericGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginGenericKleinSupport

/-! The actual cubic and retained one-orbit conditions force the exact
valence counts of the finite original physical fan. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "P" => S.atlas.scaling (S.labels i)

private theorem actual_origin_three_distinct_contact_card (a b c : ℂ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a,b,c} : Set ℂ).ncard = 3 := by
  have h : a ∉ ({b,c} : Set ℂ) := by simp [hab,hac]
  rw [Set.ncard_insert_of_notMem h,Set.ncard_pair hbc]

/-- Every true positive original quotient face is exactly trivalent on the
actual generic cubic locus. -/
theorem actual_origin_positive_valence_eq_three_of_cubic
    (hCubic : let _ := S.discrete
              let _ := S.free
              ActualOriginCubicContacts Γ P)
    (e : ActualOriginPositiveCenter S i) : actualOriginPositiveFaceValence S i e = 3 := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  let w := actualOriginPositiveCenterLift S i e
  let M (d : Γ) := P⁻¹ * ((d⁻¹ : Γ) : SL(2, ℝ))
  let u (d : Γ) := originKleinPole (M d)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  obtain ⟨d,hd,hMaj,hTouch⟩ := actual_origin_boundary_support_at_every_point Γ P p hp hP w
  let L := 1 / (M d • w).im
  let Q := {z : ℂ | ‖z‖ = 1 ∧ originKleinBoundaryWeight Γ P z = originKleinSupportPlane w L z}
  let N := actualOriginNearestPoles Γ P w
  have hN : Q = N := by
    dsimp only [Q]
    rw [actual_origin_positive_support_contacts_eq_nearest Γ P p hp hP w L hd hMaj
      ⟨u d,originKleinPole_norm _,hTouch⟩]
    ext z
    constructor
    · rintro ⟨a,he,ha⟩
      exact ⟨a,he.symm,ha⟩
    · rintro ⟨a,he,ha⟩
      exact ⟨a,he.symm,ha⟩
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := (actual_origin_positive_center_lift_spec S i e).1
  have hQA : u a ∈ Q := hN.symm ▸ (show u a ∈ N from ⟨a,rfl,ha⟩)
  have hQB : u b ∈ Q := hN.symm ▸ (show u b ∈ N from ⟨b,rfl,hb⟩)
  have hQC : u c ∈ Q := hN.symm ▸ (show u c ∈ N from ⟨c,rfl,hc⟩)
  have hSign : orient (u a) (u b) (u c) ≠ 0 := by
    intro h
    rcases originKlein_ideal_point_on_line (originKleinPole_norm (M a))
      (originKleinPole_norm (M b)) (originKleinPole_norm (M c)) hab h with he | he
    · exact hac he.symm
    · exact hbc he.symm
  have hCub : ActualOriginCubicContacts Γ P := hCubic
  change N.ncard = 3
  rw [←hN]
  rcases lt_or_gt_of_ne hSign with hNeg | hPos
  · have hPos' : 0 < orient (u b) (u a) (u c) := by rw [orient_reverse]; exact neg_pos.mpr hNeg
    rw [show Q = {u b,u a,u c} from hCub w L hd hMaj _ _ _ hQB hQA hQC hPos']
    exact actual_origin_three_distinct_contact_card _ _ _ hab.symm hbc hac
  · rw [show Q = {u a,u b,u c} from hCub w L hd hMaj _ _ _ hQA hQB hQC hPos]
    exact actual_origin_three_distinct_contact_card _ _ _ hab hac hbc

/-- Each retained actual cusp has exactly one true contact in one original
width-one period on the single-orbit locus. -/
theorem actual_origin_retained_valence_eq_one_of_single_orbit
    (hSingle : let _ := S.discrete
               let _ := S.free
               ActualOriginSingleNullOrbit Γ P)
    (j : {j : Fin n // j ≠ i}) : actualOriginRetainedPeriodValence S i j = 1 := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  let f := S.atlas.generator (S.labels j)
  let Q := S.atlas.scaling (S.labels j)
  let r := actualOriginRetainedSupportCoefficient S i j
  let E := actualOriginNullContactAbscissas Γ P Q r
  let T := E ∩ Ico (0 : ℝ) 1
  have h := actual_origin_retained_support_coefficient_spec S i j
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hf := atlas_generator_primitive Γ S.atlas (S.labels j)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  have hQ := atlas_generator_signed_frame Γ S.atlas (S.labels j)
  have hs : ActualOriginSingleNullOrbit Γ P := hSingle
  have hS : ∀ a ∈ E, ∀ b ∈ E, ∃ q : ℤ, b = a + (q : ℝ) := hs Q f r hf hQ h.1 h.2.1
  obtain ⟨a,ha,hUnique⟩ := (actual_origin_null_single_orbit_iff_unique_period_contact Γ P Q p f
    hp hP hQ r h.2.2).mp hS
  change T.ncard = 1
  apply Set.ncard_eq_one.mpr
  refine ⟨a,?_⟩
  ext b
  rw [Set.mem_singleton_iff]
  exact ⟨hUnique b,fun h => h.symm ▸ ha⟩

/-- Exact original fan valences at one of the actual labelled cusps. -/
abbrev ActualOriginExactFanValences : Prop :=
  (∀ e : ActualOriginPositiveCenter S i, actualOriginPositiveFaceValence S i e = 3) ∧
    ∀ j : {j : Fin n // j ≠ i}, actualOriginRetainedPeriodValence S i j = 1

/-- The original generic labelled geometry has the exact minimal valence
at every positive face and at each retained physical cusp period. -/
theorem actual_origin_generic_labelled_fan_exact_valences
    (h : ActualOriginGenericLabelledGeometry S) :
    (∀ e : ActualOriginPositiveCenter S i, actualOriginPositiveFaceValence S i e = 3) ∧
      ∀ j : {j : Fin n // j ≠ i}, actualOriginRetainedPeriodValence S i j = 1 := by
  have h' := h i
  exact ⟨actual_origin_positive_valence_eq_three_of_cubic S i h'.1,
    actual_origin_retained_valence_eq_one_of_single_orbit S i h'.2⟩

/-- The unique original retained period forces every true radial fan base
to run across exactly one primitive physical cusp period. -/
theorem actual_origin_retained_fan_pair_width_one_of_period_valence
    (t : ActualOriginNullFanCell S i)
    (hVal : actualOriginRetainedPeriodValence S i t.1 ≤ 1) : t.2.val.2 = t.2.val.1 + 1 := by
  let _ := S.discrete
  let _ := S.free
  let j := t.1
  let Q := S.atlas.scaling (S.labels j)
  let p := S.atlas.generator (S.labels i)
  let f := S.atlas.generator (S.labels j)
  let r := actualOriginRetainedSupportCoefficient S i j
  let E := actualOriginNullContactAbscissas Γ P Q r
  let a := t.2.val.1
  let b := t.2.val.2
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  have hQ := atlas_generator_signed_frame Γ S.atlas (S.labels j)
  have hAdj : AdjacentKleinFanPair E a b := t.2.property.1
  have hSingle (x : ℝ) (hx : x ∈ E) (y : ℝ) (hy : y ∈ E) :
      ∃ k : ℤ, y = x + (k : ℝ) :=
    actual_origin_retained_single_orbit_of_period_valence S i j
      hVal x hx y hy
  obtain ⟨m,hm⟩ := hSingle a hAdj.1 b hAdj.2.1
  have hPos : 0 < (m : ℝ) := by linarith only [hAdj.2.2.1,hm]
  have hOne : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ m by have := Int.cast_pos.mp hPos; omega)
  have ha : a+1 ∈ E := by
    simpa only [Int.cast_one] using
      actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r a hAdj.1 1
  exact le_antisymm
    (le_of_not_gt (fun hb => hAdj.2.2.2 (a+1) ha ⟨lt_add_one _,hb⟩))
    (by linarith only [hm,hOne])

/-- Generic labelled geometry supplies the exact width-one retained pair. -/
theorem actual_origin_retained_fan_pair_width_one (h : ActualOriginGenericLabelledGeometry S)
    (t : ActualOriginNullFanCell S i) : t.2.val.2 = t.2.val.1 + 1 :=
  actual_origin_retained_fan_pair_width_one_of_period_valence S i t
    ((actual_origin_generic_labelled_fan_exact_valences S i h).2 t.1).le

end WP.V5.Brownian.BC
