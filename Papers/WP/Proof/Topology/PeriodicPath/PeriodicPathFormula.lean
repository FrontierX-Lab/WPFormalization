import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic

noncomputable section
open Set

namespace WP.Topology.PeriodicPathLift

variable {X : Type*} [TopologicalSpace X]

/-- The canonical half-open fundamental-domain parameter. -/
def fractionParameter (t : ℝ) : unitInterval :=
  ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

theorem fractionParameter_mem_Ico (t : ℝ) :
    fractionParameter t ∈ Ico (0 : unitInterval) 1 :=
  ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩

@[simp] theorem fractionParameter_add_int (t : ℝ) (n : ℤ) :
    fractionParameter (t + n) = fractionParameter t := by
  apply Subtype.ext
  exact Int.fract_add_intCast t n

/-- The actual all-real extension, before proving continuity at integer joins. -/
def periodicFun (T : X ≃ₜ X) (F : C(unitInterval, X)) (t : ℝ) : X :=
  (T ^ (Int.floor t)) (F (fractionParameter t))

theorem periodicFun_add_int (T : X ≃ₜ X) (F : C(unitInterval, X)) (t : ℝ) (n : ℤ) :
    periodicFun T F (t + n) = (T ^ n) (periodicFun T F t) := by
  simp only [periodicFun, Int.floor_add_intCast, fractionParameter_add_int]
  rw [add_comm (Int.floor t) n, zpow_add, Homeomorph.mul_apply]

theorem periodicFun_eq_of_mem_Ico (T : X ≃ₜ X) (F : C(unitInterval, X))
    (t : unitInterval) (ht : t < 1) : periodicFun T F t.val = F t := by
  have hfloor : Int.floor t.val = 0 := Int.floor_eq_iff.mpr (by simpa using And.intro t.property.1 ht)
  have hfract : fractionParameter t.val = t := by
    apply Subtype.ext
    exact Int.fract_eq_self.mpr ⟨t.property.1, ht⟩
  simp only [periodicFun, hfloor, zpow_zero, hfract, Homeomorph.one_apply]

/-- Exact agreement includes the right endpoint; this is where the endpoint
compatibility is essential. -/
theorem periodicFun_eq_on_unit (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (t : unitInterval) : periodicFun T F t.val = F t := by
  by_cases ht : t = 1
  · subst t
    change periodicFun T F 1 = F 1
    have hz := periodicFun_eq_of_mem_Ico T F 0 (show (0 : unitInterval) < 1 from zero_lt_one)
    have he := periodicFun_add_int T F 0 1
    simpa only [Int.cast_one, zero_add, zpow_one] using he.trans (congrArg T hz) |>.trans hF.symm
  · exact periodicFun_eq_of_mem_Ico T F t (lt_of_le_of_ne t.property.2 ht)

/-- On every closed integer cell the extension is an ordinary continuous
translate of the original segment, including both common endpoints. -/
theorem periodicFun_on_cell (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (n : ℤ) {t : ℝ} (ht : t ∈ Icc (n : ℝ) (n + 1)) :
    periodicFun T F t = (T ^ n) (F (projIcc 0 1 zero_le_one (t - n))) := by
  let u : unitInterval := ⟨t - n, by constructor <;> linarith [ht.1, ht.2]⟩
  have hu : (u : ℝ) + n = t := by dsimp [u]; ring
  rw [← hu, periodicFun_add_int, periodicFun_eq_on_unit T F hF]
  congr 2
  apply Subtype.ext
  simp only [add_sub_cancel_right, projIcc_val]

end WP.Topology.PeriodicPathLift
