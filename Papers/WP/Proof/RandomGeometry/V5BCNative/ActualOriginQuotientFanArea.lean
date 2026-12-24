import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanPartition
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFanAreaCount
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLabelledFanSeam

/-! The actual quotient fan fills the original area and has the exact
number of genuine ideal triangles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

/-- The part of an original framed closed triangle omitted by its open cell
is contained in three actual hyperbolic lines and has zero area. -/
theorem actual_origin_framed_triangle_seam_zero (Q : SL(2, ℝ)) (a b : ℝ) (hab : a < b) :
    volume ({z : ℍ | klein z ∈ actualOriginFramedFanTriangle Q a b} \
      actualOriginNullTriangleInterior Q a b) = 0 := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let A := kleinAction G (finiteKleinIdeal a)
  let B := kleinAction G (finiteKleinIdeal b)
  let C := kleinAction G Complex.I
  have hnA : ‖A‖ = 1 :=
    (kleinAction_norm_one_iff G (finiteKleinIdeal_norm a).le).mpr (finiteKleinIdeal_norm a)
  have hnB : ‖B‖ = 1 :=
    (kleinAction_norm_one_iff G (finiteKleinIdeal_norm b).le).mpr (finiteKleinIdeal_norm b)
  have hnC : ‖C‖ = 1 := (kleinAction_norm_one_iff G (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  have hOri : 0 < orient A B C := by
    have he := (kleinAction_orient_sign_closed G _ _ Complex.I
      (finiteKleinIdeal_norm a).le (finiteKleinIdeal_norm b).le (by simp)).1
    rw [show G.val.det = 1 from Q.det_coe,one_pow,one_mul] at he
    apply he.mpr
    rw [orient_finiteIdeal_pair_infty]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (by positivity)
  have hAB : A ≠ B := by
    intro h
    rw [h] at hOri
    simp [orient] at hOri
  have hBC : B ≠ C := by
    intro h
    rw [h,orient_self_right] at hOri
    exact (lt_irrefl _ hOri)
  have hCA : C ≠ A := by
    intro h
    rw [h,orient_self_left] at hOri
    exact (lt_irrefl _ hOri)
  let U := {z : ℍ | orient A B (klein z) = 0}
  let V := {z : ℍ | orient B C (klein z) = 0}
  let W := {z : ℍ | orient C A (klein z) = 0}
  have hZ : volume ((U ∪ V) ∪ W) = 0 := measure_union_null
    (measure_union_null (actual_klein_ideal_contact_line_volume_zero A B hnA hnB hAB)
      (actual_klein_ideal_contact_line_volume_zero B C hnB hnC hBC))
    (actual_klein_ideal_contact_line_volume_zero C A hnC hnA hCA)
  apply measure_mono_null _ hZ
  intro z hz
  change klein z ∈ convexHull ℝ ({A,B,C} : Set ℂ) ∧
    klein z ∉ interior (convexHull ℝ ({A,B,C} : Set ℂ)) at hz
  rw [ideal_triangle_interior_iff_chord_signs _ _ _ _ hOri] at hz
  have h₁ := convexHull_orient_nonneg A B ({A,B,C} : Set ℂ) (by
    rintro _ (rfl | rfl | rfl) <;> simp [hOri.le]) _ hz.1
  have h₂ := convexHull_orient_nonneg B C ({A,B,C} : Set ℂ) (by
    have he : 0 ≤ orient B C A := (orient_cyclic A B C) ▸ hOri.le
    rintro _ (rfl | rfl | rfl) <;> simp [he]) _ hz.1
  have h₃ := convexHull_orient_nonneg C A ({A,B,C} : Set ℂ) (by
    have he : 0 ≤ orient C A B := (orient_cyclic C A B).symm ▸ hOri.le
    rintro _ (rfl | rfl | rfl) <;> simp [he]) _ hz.1
  by_contra! h
  have hU : orient A B (klein z) ≠ 0 := fun he => h (Or.inl (Or.inl he))
  have hV : orient B C (klein z) ≠ 0 := fun he => h (Or.inl (Or.inr he))
  have hW : orient C A (klein z) ≠ 0 := fun he => h (Or.inr he)
  exact hz.2 ⟨lt_of_le_of_ne h₁ hU.symm,lt_of_le_of_ne h₂ hV.symm,lt_of_le_of_ne h₃ hW.symm⟩

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "π" => OrbitSurface.projection S.lift.group

/-- The complement of the actual open fan has zero original quotient area. -/
theorem actual_origin_quotient_fan_open_cover_ae
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) :
    let _ := S.discrete
    let _ := S.free
    OrbitSurface.area Γ ((⋃ t : ActualOriginQuotientFanCell S i,
      π '' actualOriginQuotientFanInterior S i t)ᶜ) = 0 := by
  intro _ _
  let _ := actual_origin_quotient_fan_cells_finite S i
  let U := ⋃ t : ActualOriginQuotientFanCell S i, π '' actualOriginQuotientFanInterior S i t
  let B (t : ActualOriginQuotientFanCell S i) :=
    {z : ℍ | klein z ∈ actualOriginFramedFanTriangle (actualOriginQuotientFanFrame S i t)
      (actualOriginQuotientFanPair S i t).1 (actualOriginQuotientFanPair S i t).2} \
      actualOriginQuotientFanInterior S i t
  have hU : IsOpen U := isOpen_iUnion fun t =>
    (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
      (isOpen_interior.preimage continuous_klein)
  change OrbitSurface.area Γ Uᶜ = 0
  rw [OrbitSurface.area_apply Γ hU.measurableSet.compl]
  have hB : volume (⋃ t, ⋃ g : Γ, g • B t) = 0 :=
    measure_iUnion_null_iff.mpr fun t => measure_iUnion_null_iff.mpr fun g => by
      rw [measure_smul]
      exact actual_origin_framed_triangle_seam_zero _ _ _
        (actual_origin_quotient_fan_pair_lt S i t)
  apply measure_mono_null _ hB
  intro z hz
  obtain ⟨t,w,hw,hInside⟩ := actual_origin_quotient_fan_closed_cover S i hf (π z)
  have hOut : w ∉ actualOriginQuotientFanInterior S i t := by
    intro hIn
    exact hz.1 (mem_iUnion.mpr ⟨t,w,hIn,hw⟩)
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp hw
  exact mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨g,w,⟨hInside,hOut⟩,hg⟩⟩

/-- All the original area is the number of actual ideal triangles times π. -/
theorem actual_origin_quotient_fan_exact_area
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) :
    let _ := S.discrete
    let _ := S.free
    (OrbitSurface.area Γ univ).toReal = Real.pi * Nat.card (ActualOriginQuotientFanCell S i) := by
  intro _ _
  let _ := actual_origin_quotient_fan_cells_finite S i
  let _ := Fintype.ofFinite (ActualOriginQuotientFanCell S i)
  rw [Nat.card_eq_fintype_card]
  exact actual_origin_projected_fan_area_card Γ (actualOriginQuotientFanFrame S i)
    (fun t => (actualOriginQuotientFanPair S i t).1)
    (fun t => (actualOriginQuotientFanPair S i t).2)
    (actual_origin_quotient_fan_pair_lt S i)
    (actual_origin_quotient_fan_interior_projection_injective S i)
    (actual_origin_quotient_fan_projected_interiors_pairwise S i)
    (actual_origin_quotient_fan_open_cover_ae S i hf)

/-- On the original genus-zero surface with `n` total cusps, the physical
fan has exactly `2 * n - 4` triangles. -/
theorem actual_origin_quotient_fan_genus_zero_card (hn : 2 ≤ n)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (hArea : let _ := S.discrete
             let _ := S.free
             (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2)) :
    Nat.card (ActualOriginQuotientFanCell S i) = 2 * n - 4 := by
  have h := actual_origin_quotient_fan_exact_area S i hf
  dsimp only at h hArea
  rw [hArea] at h
  have hEq : (Nat.card (ActualOriginQuotientFanCell S i) : ℝ) = 2 * (n : ℝ) - 4 := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    nlinarith only [h]
  have hCast : ((2 * n - 4 : ℕ) : ℝ) = 2 * (n : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul]
    norm_num
  exact_mod_cast hEq.trans hCast.symm

end WP.V5.Brownian.BC
