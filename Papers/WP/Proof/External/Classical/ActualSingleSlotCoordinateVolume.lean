import Papers.WP.Proof.External.Classical.ActualPositiveSeamStrip
import Mathlib.MeasureTheory.Constructions.Pi

/-! The volume in a single length-twist slot, including the restriction
to strictly positive cuff lengths. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut

open Set MeasureTheory

theorem single_slot_coordinate_volume (ι : Type) [Fintype ι] [Unique ι] (i : ι) :
    MeasurePreserving (fun z : (ι → ℝ) × (ι → ℝ) => (z.1 i, z.2 i))
      (volume.restrict {z | ∀ j, 0 < z.1 j}) positiveSeamPlane := by
  have : (inferInstance : Fintype ι) = Unique.fintype := Subsingleton.elim _ _
  cases this
  let e := MeasurableEquiv.funUnique ι ℝ
  let E := e.prodCongr e
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique ι ℝ
  have hE : MeasurePreserving E volume volume := he.prod he
  have hs : {z : (ι → ℝ) × (ι → ℝ) | ∀ j, 0 < z.1 j} =
      E ⁻¹' (Ioi (0 : ℝ) ×ˢ univ) := by
    ext z
    change (∀ j, 0 < z.1 j) ↔ 0 < z.1 default ∧ z.2 default ∈ (univ : Set ℝ)
    exact ⟨fun h => ⟨h default, mem_univ _⟩,
      fun h j => by rw [Subsingleton.elim j default]; exact h.1⟩
  rw [Subsingleton.elim i default, hs]
  change MeasurePreserving E _ _
  refine ⟨hE.measurable, ?_⟩
  rw [← Measure.restrict_map hE.measurable (measurableSet_Ioi.prod MeasurableSet.univ),
    hE.map_eq, positiveSeamPlane, Measure.restrict_prod_eq_prod_univ]
  rfl

end WP.V5.GenuineChildCut
