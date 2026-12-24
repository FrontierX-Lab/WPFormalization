import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! A proper morphism that is finite on each reduced irreducible component is finite. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WPPapers

theorem actualProper_isFinite_of_finiteOn_components
    {X Y : Scheme.{0}} [NoetherianSpace X] (f : X ⟶ Y) [IsProper f]
    (h : ∀ (C : Set X) (hC : C ∈ irreducibleComponents X),
      IsFinite ((vanishingIdeal (⟨C, isClosed_of_mem_irreducibleComponents C hC⟩ :
        Closeds X)).subschemeι ≫ f)) :
    IsFinite f := by
  classical
  let L := {C : Set X // C ∈ irreducibleComponents X}
  let : Finite L := (NoetherianSpace.finite_irreducibleComponents (α := ↥X)).to_subtype
  let I (C : L) :=
    vanishingIdeal (⟨C.val, isClosed_of_mem_irreducibleComponents _ C.property⟩ : Closeds X)
  let : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f fun y => by
    have hf (C : L) : ((I C).subschemeι '' (((I C).subschemeι ≫ f) ⁻¹' {y})).Finite := by
      let : IsFinite ((I C).subschemeι ≫ f) := h C.val C.property
      exact (((I C).subschemeι ≫ f).finite_preimage_singleton y).image _
    apply (Set.finite_iUnion hf).subset
    intro x hx
    have hxCover : x ∈ ⋃₀ irreducibleComponents X := by
      rw [sUnion_irreducibleComponents]
      trivial
    obtain ⟨C, hC, hxC⟩ := hxCover
    let D : L := ⟨C, hC⟩
    have hr : x ∈ Set.range (I D).subschemeι := by
      rw [range_subschemeι, coe_support_vanishingIdeal]
      exact hxC
    obtain ⟨a, ha⟩ := hr
    refine Set.mem_iUnion.mpr ⟨D, ⟨a, ?_, ha⟩⟩
    change f ((I D).subschemeι a) ∈ ({y} : Set Y)
    rwa [ha]
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end WPPapers
