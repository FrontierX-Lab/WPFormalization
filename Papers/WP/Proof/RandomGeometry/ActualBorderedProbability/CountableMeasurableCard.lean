import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.SetTheory.Cardinal.ENNReal

/-! The natural cardinal of the measurable sections of a fixed countable
index is measurable, even at a parameter with infinite section. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.GenuineChildCut

theorem measurable_card_of_countable_sections
    {X A : Type*} [MeasurableSpace X] [Countable A] (s : X → A → Prop)
    (hs : ∀ a, MeasurableSet {x | s x a}) :
    Measurable (fun x => Nat.card {a // s x a}) := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun a => trivial⟩
  let T : Set (X × A) := {p | s p.1 p.2}
  have hT : T = ⋃ a : A, {x | s x a} ×ˢ {a} := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨p.2,hp,rfl⟩
    · intro hp
      obtain ⟨a,ha,he⟩ := mem_iUnion.mp hp
      change s p.1 p.2
      exact (show p.2 = a from he).symm ▸ ha
  have hTm : MeasurableSet T := by
    rw [hT]
    exact MeasurableSet.iUnion fun a => (hs a).prod (measurableSet_singleton a)
  have hCount := (measurable_measure_prodMk_left
    (ν := (Measure.count : Measure A)) hTm).ennreal_toReal.nat_floor
  convert hCount using 1
  funext x
  have hSec : Prod.mk x ⁻¹' T = {a | s x a} := rfl
  rw [hSec,Measure.count_apply ((to_countable _).measurableSet)]
  rw [Set.encard,ENNReal.toReal_enatCard,Nat.floor_natCast]
  rfl

end WP.V5.GenuineChildCut
