import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.Stalks

/-! Sections of a module sheaf supported at finitely many closed points
are recovered from their germs at those points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite Set TopologicalSpace

namespace WP.AlgebraicGeometry

universe u
variable {K : Type u} [Ring K] {X : TopCat.{u}} (F : TopCat.Sheaf (ModuleCat.{u} K) X)

private theorem closed_finite_subset_of_closed_points {s : Set X} (hs : s.Finite)
    (hclosed : ∀ y ∈ s, IsClosed ({y} : Set X)) : IsClosed s := by
  have he : (⋃ y ∈ s, ({y} : Set X)) = s := by
    ext y
    simp
  rw [← he]
  exact hs.isClosed_biUnion hclosed

/-- Extend a germ at a point of the finite closed support to a global
section with zero germs at every other point. -/
theorem exists_global_section_at_single_germ {s : Set X} (hs : s.Finite)
    (hclosed : ∀ y ∈ s, IsClosed ({y} : Set X))
    (hvanish : ∀ y ∉ s, Subsingleton (F.presheaf.stalk y))
    {x : X} (hx : x ∈ s) (a : F.presheaf.stalk x) :
    ∃ t : F.presheaf.obj (op ⊤), F.presheaf.Γgerm x t = a ∧
      ∀ y ≠ x, F.presheaf.Γgerm y t = 0 := by
  classical
  let U₀ : Opens X :=
    ⟨(s \ {x})ᶜ, (closed_finite_subset_of_closed_points (s := s \ {x}) hs.sdiff fun y hy =>
      hclosed y hy.1).isOpen_compl⟩
  have hx₀ : x ∈ U₀ := by simp [U₀]
  obtain ⟨V, hV, hxV, v, hv⟩ := F.presheaf.exists_le_germ_eq a hx₀
  let W : Opens X := ⟨{x}ᶜ, (hclosed x hx).isOpen_compl⟩
  have hW (y : X) : y ∈ W ↔ y ≠ x := by simp [W]
  let U : Bool → Opens X | false => V | true => W
  let t : ∀ b, F.presheaf.obj (op (U b)) | false => v | true => 0
  have hz (b c : Bool) (hbc : b ≠ c) (y : X) (hy : y ∈ U b ⊓ U c) : y ∉ s := by
    have hy₁ : y ∈ V := by cases b <;> cases c <;> simp_all [U]
    have hy₂ : y ∈ W := by cases b <;> cases c <;> simp_all [U]
    intro hys
    exact (hV hy₁ : y ∉ s \ {x}) ⟨hys, (hW y).mp hy₂⟩
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf U t := by
    intro b c
    by_cases hbc : b = c
    · subst c
      exact congrArg (fun f => F.presheaf.map f (t b)) (Subsingleton.elim _ _)
    · apply TopCat.Presheaf.section_ext F
      intro y hy
      exact @Subsingleton.elim (F.presheaf.stalk y) (hvanish y (hz b c hbc y hy)) _ _
  have hcover : (⊤ : Opens X) ≤ iSup U := by
    intro y _
    by_cases hy : y = x
    · exact Opens.mem_iSup.mpr ⟨false, hy.symm ▸ hxV⟩
    · exact Opens.mem_iSup.mpr ⟨true, (hW y).mpr hy⟩
  obtain ⟨T, hT, _⟩ := F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hcover t hcompat
  refine ⟨T, ?_, fun y hy => ?_⟩
  · rw [← F.presheaf.Γgerm_res_apply (i := homOfLE (le_top : V ≤ ⊤)) x hxV T]
    exact (congrArg (F.presheaf.germ V x hxV) (hT false)).trans hv
  · rw [← F.presheaf.Γgerm_res_apply (i := homOfLE (le_top : W ≤ ⊤)) y ((hW y).mpr hy) T]
    exact (congrArg (F.presheaf.germ W y ((hW y).mpr hy)) (hT true)).trans (map_zero _)

/-- The original simultaneous germ map on the global module of sections. -/
def globalSectionGerms (s : Set X) :
    F.presheaf.obj (op ⊤) →ₗ[K] ((y : s) → F.presheaf.stalk (y : X)) where
  toFun t y := F.presheaf.Γgerm (y : X) t
  map_add' a b := by funext y; exact map_add _ a b
  map_smul' c b := by funext y; exact map_smul _ c b

/-- Global sections of a module sheaf supported on finitely many closed
points coincide linearly with the product of the original stalks. -/
def globalSectionGermsEquiv {s : Set X} (hs : s.Finite)
    (hclosed : ∀ y ∈ s, IsClosed ({y} : Set X))
    (hvanish : ∀ y ∉ s, Subsingleton (F.presheaf.stalk y)) :
    F.presheaf.obj (op ⊤) ≃ₗ[K] ((y : s) → F.presheaf.stalk (y : X)) := by
  classical
  refine LinearEquiv.ofBijective (globalSectionGerms F s) ⟨?_, ?_⟩
  · intro a b hab
    apply TopCat.Presheaf.section_ext F
    intro y hy
    by_cases hy' : y ∈ s
    · exact congrFun hab ⟨y, hy'⟩
    · exact @Subsingleton.elim (F.presheaf.stalk y) (hvanish y hy') _ _
  · intro a
    let := hs.fintype
    choose t ht ht₀ using fun x : s =>
      exists_global_section_at_single_germ F hs hclosed hvanish x.property (a x)
    refine ⟨∑ x, t x, ?_⟩
    funext y
    change F.presheaf.Γgerm (y : X) (∑ x, t x) = a y
    rw [map_sum, Finset.sum_eq_single y]
    · exact ht y
    · intro z _ hzy
      exact ht₀ z y (fun hy => hzy (Subtype.ext hy.symm))
    · intro hy
      exact False.elim (hy (Finset.mem_univ y))

end WP.AlgebraicGeometry
