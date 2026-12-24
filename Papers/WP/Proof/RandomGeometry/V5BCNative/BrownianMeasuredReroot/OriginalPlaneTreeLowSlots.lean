import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLowContour
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceArcs

/-! The open low-level occupation event for the interpolated tree labels is
controlled by the actual number of low vertices. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped unitInterval
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark

private theorem cell_bound {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (volume : Measure I).real {s | ⌊(m : ℝ) * (s : ℝ)⌋₊ = i.val} ≤ 1 / (m : ℝ) := by
  rw [measureReal_def, unitInterval.volume_apply]
  have h : Subtype.val '' {s : I | ⌊(m : ℝ) * (s : ℝ)⌋₊ = i.val} ⊆
      Icc ((i.val : ℝ) / m) (((i.val : ℝ) + 1) / m) := by
    rintro _ ⟨s, hs, rfl⟩
    have h := (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) s.property.1)).mp hs
    exact ⟨(div_le_iff₀' (by positivity)).mpr h.1, (le_div_iff₀' (by positivity)).mpr h.2.le⟩
  refine (ENNReal.toReal_mono (measure_Icc_lt_top.ne) (measure_mono h)).trans ?_
  rw [Real.volume_Icc, ← sub_div, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]

theorem slots_cover {m : ℕ} (hm : 0 < m) (P : Fin m → Prop) [DecidablePred P]
    {A : Set I} (hA : ∀ s ∈ A, (s : ℝ) < 1 →
      ∀ i : Fin m, ⌊(m : ℝ) * (s : ℝ)⌋₊ = i.val → P i) :
    (volume : Measure I).real A ≤
      ((∑ i : Fin m, if P i then 1 else 0 : ℕ) : ℝ) / m := by
  let U (i : Fin m) := if P i then {s : I | ⌊(m : ℝ) * (s : ℝ)⌋₊ = i.val} else ∅
  have hs : A ⊆ {1} ∪ ⋃ i, U i := by
    intro s hs
    rcases s.property.2.eq_or_lt with h | h
    · exact Or.inl (Subtype.ext h)
    have hi : ⌊(m : ℝ) * (s : ℝ)⌋₊ < m :=
      Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) s.property.1) |>.mpr
        (mul_lt_of_lt_one_right (by positivity) h)
    let i : Fin m := ⟨_, hi⟩
    refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
    rw [show U i = _ from ite_eq_left (hA s hs h i rfl)]
    exact rfl
  have h₀ : (volume : Measure I).real {1} = 0 := by simp [measureReal_def]
  apply (measureReal_mono hs).trans
  apply (measureReal_union_le _ _).trans
  rw [h₀, zero_add, Nat.cast_sum, Finset.sum_div]
  apply (measureReal_iUnion_fintype_le _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : P i
  · simpa [U, hp] using cell_bound hm i
  · simp [U, hp]

def lowTime (r : ℝ) (z : C(I, ℝ)) : ℝ :=
  (volume : Measure I).real {s | z s + pathNegativeMinimum z < r}

variable {n : ℕ} (hn : 0 < n) (q : PlaneLabelledTree n)
local notation "T" => originalPlaneSpatialTree q
local notation "C" => originalPlaneLabelledTreeContour hn q
local notation "W" => originalPlaneSpatialContour (T) 0

theorem lowTime_le_count {R : ℕ} {r : ℝ} (hr : r + 2 * scale n ≤ scale n * R) :
    lowTime r (planeLabelPath hn (scale n) q) ≤
      (occupancy (T) R : ℝ) / n := by
  let y := floorLabel (T) 0 + (R : ℤ) - 1
  let P (i : Fin (W).length) := (C).contour.label ((C).vertex i) ≤ y
  have he : (W).length = 2 * n := originalPlaneSpatialContour_duration q
  have hlen : 0 < (W).length := by omega
  have hcount : (∑ i : Fin (W).length, if P i then 1 else 0 : ℕ) ≤ 2 * occupancy (T) R := by
    simpa only [P, y, sub_add_cancel, occupancy] using slots_le_low hn q y
  unfold lowTime
  refine le_trans (slots_cover hlen P ?_) ?_
  · intro s hs _ i hi
    change planeLabelPath hn (scale n) q s + pathNegativeMinimum _ < r at hs
    rw [planeLabelPath_minimum hn _ _ (scale_pos n).le, finiteNegativeMinimum,
      Int.cast_neg] at hs
    have hz := (abs_le.mp (slot_label_error hn q s)).1
    have hi' : (slot n s).val = i.val := by
      change ⌊(((2 * n : ℕ) : ℝ) * s.val)⌋₊ = i.val
      rw [← he]
      exact hi
    rw [hi', (C).contour_corner_fin] at hz
    have hm : ((C).contour.minimum : ℝ) ≤ floorLabel (T) 0 := by
      exact_mod_cast minimum_le_floor hn q
    change (C).contour.label ((C).vertex i) ≤ floorLabel (T) 0 + (R : ℤ) - 1
    have ht : ((C).contour.label ((C).vertex i) : ℝ) ≤
        (floorLabel (T) 0 : ℝ) + R - 1 := by
      apply le_of_mul_le_mul_left _ (scale_pos n)
      linarith only [hs, hz, hr, mul_le_mul_of_nonneg_left hm (scale_pos n).le]
    exact_mod_cast ht
  · refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount) (by positivity)).trans ?_
    rw [he, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact le_of_eq (by field_simp)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
