import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFanParameterCount
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullFanValence

/-! The actual noncubic positive polygons and multiple-site retained cusp
periods have strictly fewer intrinsic angle and width parameters. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "P" => S.atlas.scaling (S.labels i)

/-- The number of original ideal contacts of one actual positive polygon. -/
def actualOriginPositiveFaceValence (e : ActualOriginPositiveCenter S i) : ℕ :=
  Nat.card ↥(actualOriginNearestPoles Γ P (actualOriginPositiveCenterLift S i e))

/-- The number of original nearest site orbits of the retained null support
in its original width-one period. -/
def actualOriginRetainedPeriodValence (j : {j : Fin n // j ≠ i}) : ℕ :=
  Nat.card ↥(actualOriginNullContactAbscissas Γ P (S.atlas.scaling (S.labels j))
    (actualOriginRetainedSupportCoefficient S i j) ∩ Ico (0 : ℝ) 1)

private theorem actual_origin_positive_nearest_set_finite (e : ActualOriginPositiveCenter S i) :
    (actualOriginNearestPoles Γ P (actualOriginPositiveCenterLift S i e)).Finite := by
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  exact (actual_origin_nearest_poles_finite Γ P p hp hP _).1.subset (by
    rintro u ⟨a,he,ha⟩
    exact ⟨a,he.symm,ha⟩)

/-- Each actual positive center has at least three original ideal contacts. -/
theorem actual_origin_positive_face_valence_ge_three (e : ActualOriginPositiveCenter S i) :
    3 ≤ actualOriginPositiveFaceValence S i e := by
  let w := actualOriginPositiveCenterLift S i e
  let C := actualOriginNearestPoles Γ P w
  let _ : Finite C := (actual_origin_positive_nearest_set_finite S i e).to_subtype
  let M (a : Γ) := originKleinPole (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)))
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := (actual_origin_positive_center_lift_spec S i e).1
  let f : Fin 3 → ↥C := ![⟨M a,a,rfl,ha⟩, ⟨M b,b,rfl,hb⟩, ⟨M c,c,rfl,hc⟩]
  have hf : Function.Injective f := by
    intro j k he
    have h := congrArg Subtype.val he
    fin_cases j <;> fin_cases k <;> simp_all [f,M]
  have hCard := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_fin,actualOriginPositiveFaceValence,C,w] using hCard

private theorem actual_origin_retained_period_pairs (j : {j : Fin n // j ≠ i}) :
    let Q := S.atlas.scaling (S.labels j)
    let r := actualOriginRetainedSupportCoefficient S i j
    let E := actualOriginNullContactAbscissas Γ P Q r
    let A := {ab : ℝ × ℝ | AdjacentKleinFanPair E ab.1 ab.2}
    let F := {ab ∈ A | ab.1 ∈ Ico 0 1}
    F.Finite ∧ ∀ v ∈ A, ∃ m : ℤ, (v.1 + (m : ℝ), v.2 + (m : ℝ)) ∈ F := by
  let _ := S.discrete
  let _ := S.free
  exact actual_origin_null_fan_period_pairs Γ P (S.atlas.scaling (S.labels j)) _ _
    (atlas_generator_primitive Γ S.atlas (S.labels i))
    (atlas_generator_signed_frame Γ S.atlas (S.labels i))
    (atlas_generator_signed_frame Γ S.atlas (S.labels j)) _
    (actual_origin_retained_support_coefficient_spec S i j).1

private theorem actual_origin_retained_period_pairs_card (j : {j : Fin n // j ≠ i}) :
    Nat.card ↥({ab : ℝ × ℝ | AdjacentKleinFanPair
      (actualOriginNullContactAbscissas Γ P (S.atlas.scaling (S.labels j))
        (actualOriginRetainedSupportCoefficient S i j)) ab.1 ab.2 ∧ ab.1 ∈ Ico 0 1} : Set (ℝ × ℝ)) =
      actualOriginRetainedPeriodValence S i j := by
  let _ := S.discrete
  let _ := S.free
  have h := actual_origin_retained_support_coefficient_spec S i j
  have hCard := actual_origin_null_fan_period_valence Γ P (S.atlas.scaling (S.labels j)) _ _
    (atlas_generator_primitive Γ S.atlas (S.labels i))
    (atlas_generator_signed_frame Γ S.atlas (S.labels i))
    (atlas_generator_signed_frame Γ S.atlas (S.labels j)) _ h.1 h.2.2
  simpa only [actualOriginRetainedPeriodValence,AdjacentKleinFanPair,and_assoc] using hCard

/-- Each actual retained period has at least one original nearest positive contact. -/
theorem actual_origin_retained_period_valence_ge_one (j : {j : Fin n // j ≠ i}) :
    1 ≤ actualOriginRetainedPeriodValence S i j := by
  let _ := S.discrete
  let _ := S.free
  let Q := S.atlas.scaling (S.labels j)
  let r := actualOriginRetainedSupportCoefficient S i j
  let p := S.atlas.generator (S.labels i)
  let f := S.atlas.generator (S.labels j)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  have hQ := atlas_generator_signed_frame Γ S.atlas (S.labels j)
  let E := actualOriginNullContactAbscissas Γ P Q r
  let A := {ab : ℝ × ℝ | AdjacentKleinFanPair E ab.1 ab.2}
  let F := {ab ∈ A | ab.1 ∈ Ico 0 1}
  have hSpec := actual_origin_retained_support_coefficient_spec S i j
  let _ : Finite ↥F := (actual_origin_retained_period_pairs S i j).1.to_subtype
  obtain ⟨a,b,ha,hb,ha₀,hb₀,hAdj⟩ := actual_origin_null_contact_has_consecutive_pair Γ P Q p f
    hp hP hQ r hSpec.1 0 hSpec.2.2
  have hAb : (a,b) ∈ A := ⟨ha,hb,ha₀.trans_lt hb₀,hAdj⟩
  obtain ⟨m,hm⟩ := (actual_origin_retained_period_pairs S i j).2 (a,b) hAb
  let _ : Nonempty ↥F := ⟨⟨_,hm⟩⟩
  rw [←actual_origin_retained_period_pairs_card S i j]
  change 0 < Nat.card ↥F
  exact Finite.card_pos

/-- The original complete quotient triangulation counts each positive face
as valence minus two, and each retained null fan as its actual period valence. -/
theorem actual_origin_quotient_fan_card_of_valences
    [Fintype (ActualOriginPositiveCenter S i)] [Fintype {j : Fin n // j ≠ i}] :
    Nat.card (ActualOriginQuotientFanCell S i) =
      (∑ e : ActualOriginPositiveCenter S i, (actualOriginPositiveFaceValence S i e - 2)) +
        ∑ j : {j : Fin n // j ≠ i}, actualOriginRetainedPeriodValence S i j := by
  let C (e : ActualOriginPositiveCenter S i) :=
    actualOriginNearestPoles Γ P (actualOriginPositiveCenterLift S i e)
  let L (e : ActualOriginPositiveCenter S i) :=
    ↥(actualOriginPositiveFanPairs (actualOriginPositiveAnchor S i e) (C e))
  let F (j : {j : Fin n // j ≠ i}) := {ab : ℝ × ℝ // AdjacentKleinFanPair
    (actualOriginNullContactAbscissas Γ P (S.atlas.scaling (S.labels j))
      (actualOriginRetainedSupportCoefficient S i j)) ab.1 ab.2 ∧ ab.1 ∈ Ico 0 1}
  let _ : ∀ e, Finite (L e) := fun e => (actual_origin_positive_fan_pairs_finite _ _
    (actual_origin_positive_nearest_set_finite S i e)).to_subtype
  let _ : ∀ j, Finite (F j) := fun j => (actual_origin_retained_period_pairs S i j).1.to_subtype
  have hL (e : ActualOriginPositiveCenter S i) :
      Nat.card (L e) = actualOriginPositiveFaceValence S i e - 2 :=
    actual_origin_positive_fan_pairs_card _ _ (actual_origin_positive_nearest_set_finite S i e)
      (actual_origin_nearest_pole_norm Γ P (actualOriginPositiveCenterLift S i e))
      (actual_origin_positive_anchor_mem S i e)
  have hF (j : {j : Fin n // j ≠ i}) : Nat.card (F j) = actualOriginRetainedPeriodValence S i j :=
    actual_origin_retained_period_pairs_card S i j
  change Nat.card ((Sigma L) ⊕ Sigma F) = _
  rw [Nat.card_sum,Nat.card_sigma,Nat.card_sigma]
  simp only [hL,hF]

/-- Every genuinely noncubic polygon or multiorbit retained period lies
in a lower intrinsic dimension for the original genus-zero quotient. -/
theorem actual_origin_degenerate_fan_parameter_count
    [Fintype (ActualOriginPositiveCenter S i)] [Fintype {j : Fin n // j ≠ i}]
    (hn : 2 ≤ n)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (hArea : let _ := S.discrete
             let _ := S.free
             (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2)) :
    let d := actualOriginPositiveFaceValence S i
    let m := actualOriginRetainedPeriodValence S i
    let parameters := (∑ e, (d e - 1)) + (∑ j, (m j - 1))
    let excess := (∑ e, (d e - 3)) + (∑ j, (m j - 1))
    parameters + excess + 4 = 2 * (n-1) ∧
      (((∃ e, 3 < d e) ∨ (∃ j, 1 < m j)) → parameters < 2 * (n-1) - 4) := by
  intro d m parameters excess
  have hC := Nat.card_congr (Equiv.optionSubtypeNe i)
  rw [Finite.card_option,Nat.card_eq_fintype_card,Nat.card_fin] at hC
  have hI : Fintype.card {j : Fin n // j ≠ i} = n-1 := by omega
  have hCard := actual_origin_quotient_fan_genus_zero_card S i hn hf hArea
  rw [actual_origin_quotient_fan_card_of_valences S i] at hCard
  have hTriangles : (∑ e, (d e - 2)) + (∑ j, m j) + 2 = 2 * Fintype.card {j : Fin n // j ≠ i} := by
    change (∑ e, (actualOriginPositiveFaceValence S i e - 2)) +
      (∑ j, actualOriginRetainedPeriodValence S i j) + 2 = _
    omega
  have h := actual_origin_fan_parameter_count d m (actual_origin_positive_face_valence_ge_three S i)
    (actual_origin_retained_period_valence_ge_one S i) hTriangles
  dsimp only at h
  rw [hI] at h
  exact h.2

end WP.V5.Brownian.BC
