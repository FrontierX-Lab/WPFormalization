import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! A chosen relative section lifts to the actual étale chart after the canonical étale base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.Geometry.Prestable

variable {X S U : Scheme} (f : X ⟶ S) (s : S ⟶ X) (e : U ⟶ X)

/-- The base on which the actual section has a lift to the given chart. -/
abbrev markedEtaleBase := pullback s e

/-- Its projection to the original base. -/
abbrev markedEtaleBaseToOriginal : markedEtaleBase s e ⟶ S := pullback.fst s e

/-- The points of the new base lie exactly over marks in the range of the chart. -/
theorem markedEtaleBaseToOriginal_range : Set.range (markedEtaleBaseToOriginal s e) = s ⁻¹' Set.range e :=
  Scheme.Pullback.range_fst s e

/-- When the chosen chart is étale, so is the actual base change for lifting the mark. -/
theorem markedEtaleBaseToOriginal_etale [Etale e] : Etale (markedEtaleBaseToOriginal s e) := inferInstance

/-- The original total scheme over the base selected by the lifted mark. -/
abbrev markedEtaleChangedFamily := pullback f (markedEtaleBaseToOriginal s e)

/-- The given chart pulled back to that actual total scheme. -/
abbrev markedEtaleChangedChart := pullback (pullback.fst f (markedEtaleBaseToOriginal s e)) e

/-- The changed chart remains étale over the changed total scheme. -/
theorem markedEtaleChangedChart_etale [Etale e] :
    Etale (pullback.fst (pullback.fst f (markedEtaleBaseToOriginal s e)) e) := inferInstance

variable (hs : s ≫ f = 𝟙 S)

/-- The given section on the actual base-changed family. -/
def markedEtaleChangedSection : markedEtaleBase s e ⟶ markedEtaleChangedFamily f s e :=
  pullback.lift (markedEtaleBaseToOriginal s e ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

/-- The chosen section lifts to the actual changed étale chart. -/
def markedEtaleChangedSectionLift : markedEtaleBase s e ⟶ markedEtaleChangedChart f s e :=
  pullback.lift (markedEtaleChangedSection f s e hs) (pullback.snd s e) (by
    rw [markedEtaleChangedSection, pullback.lift_fst, pullback.condition])

/-- The lift projects to the original section on the actual changed family. -/
theorem markedEtaleChangedSectionLift_factor :
    markedEtaleChangedSectionLift f s e hs ≫ pullback.fst (pullback.fst f (markedEtaleBaseToOriginal s e)) e =
      markedEtaleChangedSection f s e hs :=
  pullback.lift_fst _ _ _

/-- The lift is a section of the actual changed étale chart over the new base. -/
theorem markedEtaleChangedSectionLift_section :
    markedEtaleChangedSectionLift f s e hs ≫
      (pullback.fst (pullback.fst f (markedEtaleBaseToOriginal s e)) e ≫
        pullback.snd f (markedEtaleBaseToOriginal s e)) = 𝟙 _ := by
  rw [← Category.assoc, markedEtaleChangedSectionLift_factor, markedEtaleChangedSection, pullback.lift_snd]

/-- The lift uses exactly the chosen chart point map into the original étale chart. -/
theorem markedEtaleChangedSectionLift_toChart :
    markedEtaleChangedSectionLift f s e hs ≫ pullback.snd (pullback.fst f (markedEtaleBaseToOriginal s e)) e =
      pullback.snd s e :=
  pullback.lift_snd _ _ _

end WP.Geometry.Prestable
