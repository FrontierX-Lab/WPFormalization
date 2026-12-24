import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! An actual open containing a residue fibre contains a full proper relative neighbourhood. -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

/-- Any open of the original total scheme containing the whole residue fibre contains the
inverse image of a neighbourhood of the original point. -/
theorem actualProper_residueFibre_open_neighbourhood
    {X S : Scheme.{0}} (p : X ⟶ S) [IsProper p] (s : S) (U : X.Opens)
    (hU : Set.range (p.fiberι s) ⊆ U) :
    ∃ V : S.Opens, s ∈ V ∧ p ⁻¹ᵁ V ≤ U := by
  let V : S.Opens := ⟨(p '' (U : Set X)ᶜ)ᶜ,
    (p.isClosedMap (U : Set X)ᶜ U.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨V, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx, hxs⟩ := h
    have hF : x ∈ Set.range (p.fiberι s) := by
      rw [p.range_fiberι]
      exact hxs
    exact hx (hU hF)
  · intro x hx
    by_contra hxu
    exact hx ⟨x, hxu, rfl⟩

end WP.AlgebraicGeometry
