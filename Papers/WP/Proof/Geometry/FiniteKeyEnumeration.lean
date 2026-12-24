import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic

noncomputable section
open Set

namespace WP.Geometry.PlanarVertices

variable {α : Type*}

/-- The actual key order on the given finite set, after proving that its keys are distinct. -/
abbrev finiteKeyOrder (V : Finset α) (f : α → ℝ) (hf : Set.InjOn f (V : Set α)) :
    LinearOrder V :=
  LinearOrder.lift' (fun v : V => f v) (fun v w h => Subtype.ext (hf v.2 w.2 h))

/-- Finite sorting by the original key function.  This enumerates exactly all points of V. -/
def increasingEnumeration (V : Finset α) (f : α → ℝ) (hf : Set.InjOn f (V : Set α)) :
    Fin V.card ≃ V := by
  letI : LinearOrder V := finiteKeyOrder V f hf
  exact (Fintype.orderIsoFinOfCardEq V (Fintype.card_coe V)).toEquiv

theorem increasingEnumeration_strictMono (V : Finset α) (f : α → ℝ)
    (hf : Set.InjOn f (V : Set α)) :
    StrictMono (fun i => f (increasingEnumeration V f hf i : α)) := by
  let : LinearOrder V := finiteKeyOrder V f hf
  exact (Fintype.orderIsoFinOfCardEq V (Fintype.card_coe V)).strictMono

theorem increasingEnumeration_range (V : Finset α) (f : α → ℝ)
    (hf : Set.InjOn f (V : Set α)) :
    Set.range (fun i => (increasingEnumeration V f hf i : α)) = (V : Set α) := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact (increasingEnumeration V f hf i).2
  · intro hv
    exact ⟨(increasingEnumeration V f hf).symm ⟨v, hv⟩,
      congrArg Subtype.val ((increasingEnumeration V f hf).apply_symm_apply ⟨v, hv⟩)⟩

theorem increasingEnumeration_injective (V : Finset α) (f : α → ℝ)
    (hf : Set.InjOn f (V : Set α)) :
    Function.Injective (fun i => (increasingEnumeration V f hf i : α)) :=
  Subtype.val_injective.comp (increasingEnumeration V f hf).injective

end WP.Geometry.PlanarVertices
