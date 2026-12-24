import Papers.WP.Proof.Topology.PeriodicPath.PeriodicPathFormula
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.LocallyFinite
import Mathlib.Order.Filter.AtTopBot.Archimedean

noncomputable section
open Set Filter

namespace WP.Topology.PeriodicPathLift

variable {X : Type*} [TopologicalSpace X]

/-- The closed unit integer intervals form a locally finite cover of the
whole real line, including all negative cells. -/
theorem locallyFinite_integerCells :
    LocallyFinite (fun n : ℤ => Icc (n : ℝ) (n + 1)) := by
  have hm : Monotone (fun n : ℤ => (n : ℝ) + 1) := by
    intro n m h
    have hreal : (n : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr h
    dsimp
    linarith
  apply locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
  exact hm.tendsto_atBot_atBot fun b => ⟨Int.floor (b - 1), by linarith [Int.floor_le (b - 1)]⟩

theorem integerCells_cover : (⋃ n : ℤ, Icc (n : ℝ) (n + 1)) = univ := by
  apply eq_univ_of_forall
  intro t
  exact mem_iUnion.mpr ⟨Int.floor t, Int.floor_le t, (Int.lt_floor_add_one t).le⟩

/-- Endpoint compatibility proves continuity across every integer seam; no
local embedding or regularity assumption is used. -/
theorem continuous_periodicFun (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) : Continuous (periodicFun T F) := by
  apply locallyFinite_integerCells.continuous integerCells_cover (fun _ => isClosed_Icc)
  intro n
  have hc : Continuous (fun t : ℝ => (T ^ n) (F (projIcc 0 1 zero_le_one (t - n)))) :=
    (T ^ n).continuous.comp (F.continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const)))
  exact hc.continuousOn.congr fun t ht => periodicFun_on_cell T F hF n ht

/-- The actual continuous all-real equivariant extension. -/
def periodicExtension (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) : C(ℝ, X) :=
  ⟨periodicFun T F, continuous_periodicFun T F hF⟩

@[simp] theorem periodicExtension_formula (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (t : ℝ) :
    periodicExtension T F hF t = (T ^ Int.floor t) (F (fractionParameter t)) := rfl

theorem periodicExtension_on_unit (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (t : unitInterval) :
    periodicExtension T F hF t.val = F t := periodicFun_eq_on_unit T F hF t

theorem periodicExtension_add_int (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (t : ℝ) (n : ℤ) :
    periodicExtension T F hF (t + n) = (T ^ n) (periodicExtension T F hF t) :=
  periodicFun_add_int T F t n

theorem periodicExtension_add_one (T : X ≃ₜ X) (F : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (t : ℝ) :
    periodicExtension T F hF (t + 1) = T (periodicExtension T F hF t) := by
  simpa only [Int.cast_one, zpow_one] using periodicExtension_add_int T F hF t 1

end WP.Topology.PeriodicPathLift
