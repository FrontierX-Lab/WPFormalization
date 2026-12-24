import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalNormalizedContourPhases
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourCyclicReroot

/-! The original cyclic rotation of the real contour clock agrees with
the same angular tree's exact integer visit rotation at its grid corners. -/

noncomputable section
set_option autoImplicit false

open scoped unitInterval

namespace WP.V5.Brownian.BC

open WP.V5.Brownian.MeasuredReroot

/-- Unit-time phase at the start of an actual visit of a finite clock. -/
def contourGridPhase {D : ℕ} (i : Fin D) : I :=
  ⟨(i.val : ℝ) / (D : ℝ), ⟨by positivity,
    (div_le_one (by exact_mod_cast i.isLt.bot_lt)).mpr (Nat.cast_le.mpr i.isLt.le)⟩⟩

/-- The periodic phase of the true real-time rotation at the grid agrees
with the literal original integer visit index. -/
theorem finiteContourRotate_eq_grid_phase {D : ℕ} (r i : Fin D) :
    Int.fract (finiteContourRotate (contourGridPhase r) (contourGridPhase i) : ℝ) =
      Int.fract (contourGridPhase
        (⟨(r.val + i.val) % D,Nat.mod_lt _ r.isLt.bot_lt⟩ : Fin D) : ℝ) := by
  let s := r.val + i.val
  let d := (D : ℝ)
  let a := (r.val : ℝ) / d + (i.val : ℝ) / d
  have hD : 0 < d := by dsimp only [d]; exact_mod_cast r.isLt.bot_lt
  have hSum : a = (s : ℝ) / d := by simp only [a,s,Nat.cast_add,add_div]
  change Int.fract (if a ≤ 1 then a else a - 1) = Int.fract (((s % D : ℕ) : ℝ) / d)
  rcases lt_trichotomy s D with h | h | h
  · have hUnit : a ≤ 1 := (hSum.trans_le ((div_le_one hD).mpr (Nat.cast_le.mpr h.le)))
    rw [ite_eq_left hUnit, Nat.mod_eq_of_lt h, hSum]
  · have hUnit : a = 1 := by rw [hSum,h,show (D : ℝ) = d from rfl,div_self hD.ne']
    rw [hUnit, ite_eq_left le_rfl, h, Nat.mod_self, Nat.cast_zero,zero_div]
    norm_num
  · have hUnit : ¬ a ≤ 1 := by
      rw [hSum,div_le_one hD]
      exact not_le_of_gt (Nat.cast_lt.mpr h)
    have hMod : s % D = s - D := by
      rw [Nat.mod_eq_sub_mod h.le, Nat.mod_eq_of_lt (by
        have hR := r.isLt
        have hI := i.isLt
        dsimp only [s]
        omega)]
    rw [ite_eq_right hUnit,hMod,hSum,Nat.cast_sub h.le]
    change Int.fract ((s : ℝ) / d - 1) = Int.fract (((s : ℝ) - d) / d)
    rw [sub_div,div_self hD.ne']

/-- The real-time phase and the actual old visit index of angular
reroot coincide at each new physical contour grid. -/
theorem physicalLeafReroot_grid_phase (t : FiniteTree) (k : ℕ) (r : PhysicalContourRank t)
    (i : PhysicalContourRank (physicalLeafReroot t k)) :
    Int.fract (finiteContourRotate (contourGridPhase r) (contourGridPhase i) : ℝ) =
      Int.fract (contourGridPhase (physicalLeafRerootOldRank t k r i) : ℝ) := by
  let j := Fin.cast (physicalLeafReroot_duration t k).symm i
  have hClock : contourGridPhase j = contourGridPhase i := by
    apply Subtype.ext
    change (i.val : ℝ) / (finiteContourEdgeVisits t).length =
      (i.val : ℝ) / (finiteContourEdgeVisits (physicalLeafReroot t k)).length
    rw [physicalLeafReroot_duration t k]
  rw [← hClock]
  exact finiteContourRotate_eq_grid_phase r j

end WP.V5.Brownian.BC
