import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Maps.Basic

/-! Exceptional attachment and interior pass through the two original étale comparisons. -/

noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem exists_open_isolating_fibre_point {A X : Type} [TopologicalSpace A]
    (a : A → X) (x : A) (h : IsDiscrete (a ⁻¹' ({a x} : Set X))) :
    ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, a y = a x → y = x := by
  obtain ⟨U, hU, hUD⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp h x rfl
  have hx : x ∈ U ∩ a ⁻¹' ({a x} : Set X) := hUD.symm ▸ mem_singleton x
  exact ⟨U, hU, hx.1, fun y hy he => Set.mem_singleton_iff.mp (hUD ▸ show y ∈ _ from ⟨hy, he⟩)⟩

variable {A Q E X M N : Type}
variable [TopologicalSpace A] [TopologicalSpace Q] [TopologicalSpace E] [TopologicalSpace M]
variable (a : A → X) (b : A → N) (J : Q → A)
variable (j : Q → E) (d : Q → M) (c : E → X) (c₀ : M → N)
variable (ha : c ∘ j = a ∘ J) (hb : c₀ ∘ d = b ∘ J)

include ha hb in
/-- Attachment to the closure of the surviving branch in the standard node
detects attachment in the actual original contraction. -/
theorem actualEtale_attachment_mem_closure (hJ : Continuous J) (hj : Continuous j)
    (hd : IsOpenMap d) (z : Q)
    (hDisc : IsDiscrete (a ⁻¹' ({a (J z)} : Set X)))
    (h : d z ∈ closure (c₀ ⁻¹' ({b (J z)} : Set N)ᶜ)) :
    j z ∈ closure (c ⁻¹' ({a (J z)} : Set X)ᶜ) := by
  obtain ⟨V, hV, hzV, hIso⟩ := exists_open_isolating_fibre_point a (J z) hDisc
  have hUp := hd.preimage_closure_subset_closure_preimage h
  refine mem_closure_iff.mpr fun U hU hz => ?_
  have hU' : IsOpen ((j ⁻¹' U) ∩ J ⁻¹' V) := (hU.preimage hj).inter (hV.preimage hJ)
  obtain ⟨x, ⟨hxU, hxV⟩, hxD⟩ := mem_closure_iff.mp hUp _ hU' ⟨hz, hzV⟩
  refine ⟨j x, hxU, ?_⟩
  intro hx
  have he : a (J x) = a (J z) := (congrFun ha x).symm.trans hx
  have he' : J x = J z := hIso _ hxV he
  exact hxD (show c₀ (d x) = b (J z) from (congrFun hb x).trans (congrArg b he'))

include ha hb in
/-- An actual open neighborhood on the standard exceptional line gives an
actual open neighborhood on the original exceptional line. -/
theorem actualEtale_exceptional_mem_interior (hJ : Continuous J) (hj : IsOpenMap j)
    (hd : Continuous d) (z : Q)
    (hDisc : IsDiscrete (b ⁻¹' ({b (J z)} : Set N)))
    (h : d z ∈ interior (c₀ ⁻¹' ({b (J z)} : Set N))) :
    j z ∈ interior (c ⁻¹' ({a (J z)} : Set X)) := by
  obtain ⟨V, hV, hzV, hIso⟩ := exists_open_isolating_fibre_point b (J z) hDisc
  let W := d ⁻¹' interior (c₀ ⁻¹' ({b (J z)} : Set N)) ∩ J ⁻¹' V
  let W' := j '' W
  have hW : IsOpen W := (isOpen_interior.preimage hd).inter (hV.preimage hJ)
  have hW' : IsOpen W' := hj _ hW
  have hSub : W' ⊆ c ⁻¹' ({a (J z)} : Set X) := by
    rintro _ ⟨x, ⟨hx, hxV⟩, rfl⟩
    have hD : d x ∈ interior (c₀ ⁻¹' ({b (J z)} : Set N)) := hx
    have he : c₀ (d x) = b (J z) := (interior_subset (s := c₀ ⁻¹' ({b (J z)} : Set N))) hD
    have he' : J x = J z := hIso _ hxV ((congrFun hb x).symm.trans he)
    exact (congrFun ha x).trans (congrArg a he')
  exact (interior_maximal hSub hW') ⟨z, ⟨h, hzV⟩, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves
