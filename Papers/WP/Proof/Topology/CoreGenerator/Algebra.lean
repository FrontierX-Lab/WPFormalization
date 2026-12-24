import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
namespace WP.V5.Stage1.CoreGenerator

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℚ V]

/-- Finite genuine group generators span the image of any additive-valued
group homomorphism. No topology or surface information is a premise. -/
theorem generator_image_span (f : G →* Multiplicative V) (s : Finset G)
    (hs : Subgroup.closure (s : Set G) = ⊤) :
    Submodule.span ℚ (range (fun g => (f g).toAdd)) =
      Submodule.span ℚ ((fun g => (f g).toAdd) '' (s : Set G)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    have hg : g ∈ Subgroup.closure (s : Set G) := by rw [hs]; trivial
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact Submodule.subset_span ⟨g, hg, rfl⟩
    | one => simpa only [SetLike.mem_coe,map_one, toAdd_one] using
        (Submodule.zero_mem (Submodule.span ℚ ((fun g => (f g).toAdd) '' (s : Set G))))
    | mul a b _ _ ha hb =>
        simpa only [SetLike.mem_coe,map_mul, toAdd_mul] using Submodule.add_mem _ ha hb
    | inv a _ ha =>
        simpa only [SetLike.mem_coe,map_inv, toAdd_inv] using Submodule.neg_mem _ ha
  · exact Submodule.span_mono (image_subset_range _ _)

/-- The same actual finite generators also prove finite-dimensionality;
this prevents the finrank estimate from relying on its infinite-dimensional
zero convention. -/
theorem finite_of_generator_span (f : G →* Multiplicative V)
    (hf : Submodule.span ℚ (range (fun g => (f g).toAdd)) = ⊤)
    (s : Finset G) (hs : Subgroup.closure (s : Set G) = ⊤) :
    Module.Finite ℚ V := by
  classical
  rw [Module.finite_def]
  refine ⟨s.image (fun g => (f g).toAdd),?_⟩
  simpa only [Finset.coe_image] using (generator_image_span f s hs).symm.trans hf

/-- A spanning homomorphic loop image gives the finite generator bound by
proved group closure induction and finite-dimensional linear algebra. -/
theorem finrank_le_generator_card (f : G →* Multiplicative V)
    (hf : Submodule.span ℚ (range (fun g => (f g).toAdd)) = ⊤)
    (s : Finset G) (hs : Subgroup.closure (s : Set G) = ⊤) :
    Module.finrank ℚ V ≤ s.card := by
  classical
  have hspan : Submodule.span ℚ
      (s.image (fun g => (f g).toAdd) : Set V) = ⊤ := by
    simpa only [Finset.coe_image] using (generator_image_span f s hs).symm.trans hf
  calc
    Module.finrank ℚ V = Module.finrank ℚ (Submodule.span ℚ
        (s.image (fun g => (f g).toAdd) : Set V)) := by rw [hspan, finrank_top]
    _ ≤ (s.image (fun g => (f g).toAdd)).card := finrank_span_finset_le_card _
    _ ≤ s.card := Finset.card_image_le

end WP.V5.Stage1.CoreGenerator
