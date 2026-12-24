import Mathlib.Topology.Irreducible

/-! A marked automorphism preserves a uniquely marked exceptional component. -/

noncomputable section
set_option autoImplicit false

open Set TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {E X : Type} [TopologicalSpace E] (c : E → X) (z : E)

private abbrev exceptional := c ⁻¹' ({c z} : Set X)

/-- A closed irreducible fibre containing a neighbourhood of the mark is
the unique irreducible component containing the mark. -/
theorem exceptional_is_unique_component
    (hClosed : IsClosed (exceptional c z)) (hIrr : IsIrreducible (exceptional c z))
    (hOpen : z ∈ interior (exceptional c z)) :
    exceptional c z ∈ irreducibleComponents E ∧
      ∀ A ∈ irreducibleComponents E, z ∈ A → A = exceptional c z := by
  have hLe (A : Set E) (hA : IsPreirreducible A) (hzA : z ∈ A) : A ⊆ exceptional c z :=
    (subset_closure_inter_of_isPreirreducible_of_isOpen hA isOpen_interior ⟨z, hzA, hOpen⟩).trans
      (hClosed.closure_subset_iff.mpr (inter_subset_right.trans interior_subset))
  have hMax : exceptional c z ∈ irreducibleComponents E := by
    refine ⟨hIrr, ?_⟩
    intro A hA h
    exact hLe A hA.2 (h rfl)
  exact ⟨hMax, fun A hA hzA => Subset.antisymm (hLe A hA.1.2 hzA) (hA.2 hIrr (hLe A hA.1.2 hzA))⟩

/-- A homeomorphism fixing the mark preserves the fibres of a contraction
whose only nontrivial fibre is its exceptional component. -/
theorem actualMarkedHomeomorph_preserves_contractionFibres
    (e : E ≃ₜ E) (he : e z = z)
    (hClosed : IsClosed (exceptional c z)) (hIrr : IsIrreducible (exceptional c z))
    (hOpen : z ∈ interior (exceptional c z))
    (hInjective : Set.InjOn c (exceptional c z)ᶜ) :
    ∀ a b : E, c a = c b → c (e a) = c (e b) := by
  obtain ⟨hComp, hUniq⟩ := exceptional_is_unique_component c z hClosed hIrr hOpen
  have hMem : e '' exceptional c z ∈ irreducibleComponents E := by
    refine ⟨hIrr.image _ e.continuous.continuousOn, ?_⟩
    intro A hA hLe
    have hPre : IsIrreducible (e.symm '' A) := hA.image _ e.symm.continuous.continuousOn
    have hOrig : exceptional c z ⊆ e.symm '' A := by
      intro x hx
      exact ⟨e x, hLe ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    have hBack := hComp.2 hPre hOrig
    intro x hx
    exact ⟨e.symm x, hBack ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
  have hz : z ∈ e '' exceptional c z := ⟨z, rfl, he⟩
  have hE := hUniq _ hMem hz
  intro a b hab
  by_cases hA : a ∈ exceptional c z
  · have hB : b ∈ exceptional c z := by
      change c b = c z
      exact hab.symm.trans hA
    have hEa : e a ∈ exceptional c z := hE ▸ Set.mem_image_of_mem e hA
    have hEb : e b ∈ exceptional c z := hE ▸ Set.mem_image_of_mem e hB
    exact Eq.trans hEa hEb.symm
  · have hB : b ∉ exceptional c z := fun hB => hA (hab.trans hB)
    rw [hInjective hA hB hab]

end WP.AlgebraicGeometry.MarkedCurves
