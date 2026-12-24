import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Simultaneous smooth and disjoint marking loci on a family of actual schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X S : Scheme.{0}} (q : X ⟶ S)

/-- A proper curve has an open locus where the entire fibre lies in a specified
open of its own total space. -/
def actualProperFibreContainedOpen [IsProper q] (U : X.Opens) : S.Opens :=
  ⟨(q '' ((U : Set X)ᶜ))ᶜ, (q.isClosedMap _ U.2.isClosed_compl).isOpen_compl⟩

theorem mem_actualProperFibreContainedOpen [IsProper q] (U : X.Opens) (y : S) :
    y ∈ actualProperFibreContainedOpen q U ↔ ∀ x : X, q x = y → x ∈ U := by
  classical
  change ¬ (∃ x, x ∉ U ∧ q x = y) ↔ _
  constructor
  · intro h x e
    by_contra hx
    exact h ⟨x, hx, e⟩
  · rintro h ⟨x, hx, he⟩
    exact hx (h x he)

variable {n : ℕ} (σ : Fin n → (S ⟶ X)) (hσ : ∀ i, σ i ≫ q = 𝟙 S)

include q hσ in
private theorem mark_proj (i : Fin n) (s : S) : q (σ i s) = s :=
  congrArg (fun f : S ⟶ S => f s) (hσ i)

include hσ in
private theorem closedMark [IsProper q] (i : Fin n) : IsClosed (Set.range (σ i)) := by
  let : IsClosedImmersion (σ i ≫ q) := by rw [hσ]; infer_instance
  let : IsClosedImmersion (σ i) := IsClosedImmersion.of_comp (σ i) q
  exact (σ i).isClosedEmbedding.isClosed_range

include q hσ in
private theorem same_point_iff (i j : Fin n) (s : S) :
    σ i s ∈ Set.range (σ j) ↔ σ i s = σ j s := by
  constructor
  · rintro ⟨t, e⟩
    have et : t = s := (mark_proj q σ hσ j t).symm.trans
      ((congrArg q e).trans (mark_proj q σ hσ i s))
    subst t
    exact e.symm
  · exact fun e => ⟨s, e.symm⟩

variable [IsProper q] [LocallyOfFinitePresentation q]

include hσ in
/-- In the actual base, all marks land in the smooth locus and have distinct images
on exactly this open, with no assumption that the parameter ring is reduced. -/
def actualSmoothDisjointMarksOpen : S.Opens := by
  classical
  let V (i j : Fin n) : Set S := if i = j then Set.univ else (σ i) ⁻¹' (Set.range (σ j))ᶜ
  let E (i : Fin n) : Set S := (σ i) ⁻¹' q.smoothLocus
  refine ⟨(⋂ i, E i) ∩ ⋂ i, ⋂ j, V i j, ?_⟩
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i => q.smoothLocus.2.preimage (σ i).continuous
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases h : i = j
    · simpa only [V, h, ite_true] using (isOpen_univ : IsOpen (Set.univ : Set S))
    · have h₀ := (closedMark q σ hσ j).isOpen_compl.preimage (σ i).continuous
      simpa only [V, h, ite_false] using h₀

/-- The defining membership criterion uses the original points of the original family. -/
theorem mem_actualSmoothDisjointMarksOpen (s : S) :
    s ∈ actualSmoothDisjointMarksOpen q σ hσ ↔
      (∀ i, σ i s ∈ q.smoothLocus) ∧ ∀ i j, i ≠ j → σ i s ≠ σ j s := by
  classical
  change s ∈ (⋂ i, (σ i) ⁻¹' (q.smoothLocus : Set X)) ∩ (⋂ i, ⋂ j,
    (if i = j then Set.univ else (σ i) ⁻¹' (Set.range (σ j))ᶜ : Set S)) ↔ _
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun i j hij => ?_⟩
    have hc := h₂ i j
    simp only [hij, ite_false, Set.mem_preimage, Set.mem_compl_iff,
      same_point_iff q σ hσ] at hc
    exact hc
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun i j => ?_⟩
    by_cases hij : i = j
    · simp only [hij, ite_true, Set.mem_univ]
    · simp only [hij, ite_false]
      exact (same_point_iff q σ hσ i j s).not.mpr (h₂ i j hij)

end WP.AlgebraicGeometry.MarkedCurves
