import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

noncomputable section
open Set Filter
open scoped Topology

namespace WP.Topology.LineDiskCompactification

/-- An explicit affine order isomorphism between the two open intervals. -/
def negOneOneToUnit : Ioo (-1 : ℝ) 1 ≃o Ioo (0 : ℝ) 1 where
  toFun x := ⟨(x.val + 1) / 2, by constructor <;> linarith [x.property.1, x.property.2]⟩
  invFun t := ⟨2 * t.val - 1, by constructor <;> linarith [t.property.1, t.property.2]⟩
  left_inv x := by apply Subtype.ext; dsimp; ring
  right_inv t := by apply Subtype.ext; dsimp; ring
  map_rel_iff' := by
    intro x y
    change (x.val + 1) / 2 ≤ (y.val + 1) / 2 ↔ x.val ≤ y.val
    constructor <;> intro h <;> linarith

/-- A fixed order isomorphism from the whole real line to the open unit
interval, obtained from Mathlib's actual rational compactification. -/
def realToOpenUnit : ℝ ≃o Ioo (0 : ℝ) 1 :=
  (orderIsoIooNegOneOne ℝ).trans negOneOneToUnit

/-- Total real-valued parameter; only its restriction to `(0,1)` is used. -/
def lineParameter (t : ℝ) : ℝ :=
  if ht : t ∈ Ioo (0 : ℝ) 1 then realToOpenUnit.symm ⟨t, ht⟩ else 0

@[simp] theorem lineParameter_on_open (t : Ioo (0 : ℝ) 1) :
    lineParameter t.val = realToOpenUnit.symm t := by
  simp only [lineParameter, t.property, dite_true]

theorem continuousOn_lineParameter : ContinuousOn lineParameter (Ioo (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t : Ioo (0 : ℝ) 1 => lineParameter t.val)
  simpa only [lineParameter_on_open] using realToOpenUnit.symm.continuous

theorem lineParameter_at_left : Tendsto lineParameter (𝓝[>] (0 : ℝ)) atBot := by
  apply (tendsto_comp_coe_Ioo_atBot (show (0 : ℝ) < 1 by norm_num)).mp
  simpa only [lineParameter_on_open] using realToOpenUnit.symm.tendsto_atBot

theorem lineParameter_at_right : Tendsto lineParameter (𝓝[<] (1 : ℝ)) atTop := by
  apply (tendsto_comp_coe_Ioo_atTop (show (0 : ℝ) < 1 by norm_num)).mp
  simpa only [lineParameter_on_open] using realToOpenUnit.symm.tendsto_atTop

theorem lineParameter_surjOn : SurjOn lineParameter (Ioo (0 : ℝ) 1) univ := by
  intro x _
  refine ⟨(realToOpenUnit x).val, (realToOpenUnit x).property, ?_⟩
  rw [lineParameter_on_open, realToOpenUnit.symm_apply_apply]

theorem lineParameter_injOn : InjOn lineParameter (Ioo (0 : ℝ) 1) := by
  intro s hs t ht he
  have he' : realToOpenUnit.symm ⟨s, hs⟩ = realToOpenUnit.symm ⟨t, ht⟩ := by
    simpa only [← lineParameter_on_open] using he
  exact congrArg Subtype.val (realToOpenUnit.symm.injective he')

end WP.Topology.LineDiskCompactification
