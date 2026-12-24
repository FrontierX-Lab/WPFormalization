import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Function
namespace WP.V5.Local.FrameCoset

/-- The measurable graph criterion is proved by true standard-Borel descent;
it does not assume a measurable chosen representative. -/
theorem measurable_of_borel_graph {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [StandardBorelSpace E] [StandardBorelSpace F] (f : E → F)
    (hg : MeasurableSet {p : E × F | p.2=f p.1}) : Measurable f := by
  let S := {p : E × F | p.2=f p.1}
  let : StandardBorelSpace S := hg.standardBorel
  have hm : Measurable (fun p : S => p.val.1) := measurable_subtype_coe.fst
  have hs : Surjective (fun p : S => p.val.1) := fun x => ⟨⟨(x,f x),rfl⟩,rfl⟩
  apply (Measurable.measurable_comp_iff_of_surjective hm hs).mp
  have he : f ∘ (fun p : S => p.val.1)=(fun p : S => p.val.2) :=
    funext fun p => p.property.symm
  rw [he]
  exact measurable_subtype_coe.snd

end WP.V5.Local.FrameCoset
