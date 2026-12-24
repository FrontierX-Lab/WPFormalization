import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVertexCrossing

/-! The actual integer contour grid is read at the reflected normalized
height with the same time and size normalization as in (68). -/

noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common

/-- The unit time of an exact original opposite visit. -/
def finiteOriginIndexedSpineTime (t : StrictFiniteTree 0) (i : ℕ)
    (hi : i ≤ (finiteContourOppositeVisits t.val).length) : I :=
  ⟨(i:ℝ)/(finiteContourOppositeVisits t.val).length,
    ⟨by positivity,div_le_one (by exact_mod_cast finiteContourOppositeVisits_length_pos t.val)
      |>.mpr (by exact_mod_cast hi)⟩⟩

theorem finiteOriginIndexedSpineTime_mul (t : StrictFiniteTree 0) (i : ℕ)
    (hi : i ≤ (finiteContourOppositeVisits t.val).length) :
    ((finiteContourOppositeVisits t.val).length:ℝ)*(finiteOriginIndexedSpineTime t i hi:ℝ) = i := by
  have hD : (0:ℝ) < (finiteContourOppositeVisits t.val).length := by
    exact_mod_cast finiteContourOppositeVisits_length_pos t.val
  change ((finiteContourOppositeVisits t.val).length:ℝ)*((i:ℝ)/(finiteContourOppositeVisits t.val).length) = i
  field_simp [hD.ne']

/-- The actual step depth gives the pointwise normalized height at its
opposite visit time. The implicit root counts once in the scale. -/
theorem reverseContourClock_finiteNormalizedContourHeight_at_spine_time
    (t : StrictFiniteTree 0) (i : ℕ) (hi : i ≤ (finiteContourOppositeVisits t.val).length) :
    (reverseContourClock (finiteNormalizedContourHeight t.val)) (finiteOriginIndexedSpineTime t i hi) =
      (finiteOriginIndexedSpineDepth t i:ℝ) / Real.sqrt ((t.val.1.numLeaves:ℝ)+1) := by
  let x := finiteOriginIndexedSpineTime t i hi
  let D := (finiteContourOppositeVisits t.val).length
  let L := (finiteContourEdgeVisits t.val).length
  let S := Real.sqrt ((t.val.1.numLeaves:ℝ)+1)
  have hD : D = L := finiteContourOppositeVisits_length t.val
  have hX : (D:ℝ)*(x:ℝ) = i := finiteOriginIndexedSpineTime_mul t i hi
  have hArg : (L:ℝ)*(unitInterval.symm x:ℝ) = (D:ℝ)-i := by
    change (L:ℝ)*(1-(x:ℝ)) = _
    rw [←hD,mul_sub,mul_one,hX]
  change S⁻¹ * contourHeightAt (decode t.val.1 t.val.2) ((L:ℝ)*(unitInterval.symm x:ℝ)) = _
  rw [hArg,←finiteOriginIndexedSpineDepth_eq_contourHeightAt t i hi,div_eq_mul_inv,mul_comm]

/-- Every open time interval contains an original exact visit as soon as
its length exceeds one step of the same finite contour. -/
theorem finiteOrigin_exists_spine_time_Ioo
    (t : StrictFiniteTree 0) (a b : I)
    (hGap : 1 < ((finiteContourOppositeVisits t.val).length:ℝ)*((b:ℝ)-(a:ℝ))) :
    ∃ (i : ℕ) (hi : i ≤ (finiteContourOppositeVisits t.val).length),
      a < finiteOriginIndexedSpineTime t i hi ∧ finiteOriginIndexedSpineTime t i hi < b := by
  let D := (finiteContourOppositeVisits t.val).length
  have hD : (0:ℝ) < D := by exact_mod_cast finiteContourOppositeVisits_length_pos t.val
  let x := (D:ℝ)*(a:ℝ)
  let i := Nat.floor x + 1
  have hx : 0 ≤ x := mul_nonneg hD.le a.property.1
  have hiLow : x < (i:ℝ) := by
    have := Nat.lt_floor_add_one x
    simpa only [i,Nat.cast_add,Nat.cast_one] using this
  have hiHigh : (i:ℝ) ≤ x+1 := by
    simpa only [i,Nat.cast_add,Nat.cast_one] using add_le_add_left (Nat.floor_le hx) 1
  have hiUpper : (i:ℝ) < (D:ℝ)*(b:ℝ) := by
    change 1 < (D:ℝ)*((b:ℝ)-(a:ℝ)) at hGap
    rw [mul_sub] at hGap
    dsimp only [x] at hiHigh
    linarith only [hiHigh,hGap]
  have hi : i ≤ D := Nat.cast_le.mp
    (hiUpper.le.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left b.property.2 hD.le))
  refine ⟨i,hi,?_,?_⟩
  · change (a:ℝ) < (i:ℝ)/(D:ℝ)
    rw [lt_div_iff₀ hD,mul_comm]
    exact hiLow
  · change (i:ℝ)/(D:ℝ) < (b:ℝ)
    rw [div_lt_iff₀ hD,mul_comm]
    exact hiUpper

end WP.V5.Brownian.BC
