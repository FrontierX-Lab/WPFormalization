import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalBubble

/-! Transport of a rational tail through a neighbourhood of its centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

open scoped WP.Geometry.GeneralFieldFibre

variable {K : Type} [Field K] {X' Y' Z' : Scheme.{0}}
local notation "P" => projectiveLine K
local notation "k" => Spec (CommRingCat.of K)
local notation "π" => lineStructureMorphism K
local notation "o₀" => projectiveOrigin K


namespace Bubble

theorem origin_ground : o₀ ≫ π = 𝟙 _ := by
  rw [← affineZero_eq_origin]
  change (value (0 : K) ≫ linePolynomialChart K false) ≫ π = _
  rw [Category.assoc, linePolynomialChart_ground]
  exact value_base _

/-- The exceptional component is unchanged by a Cartesian change of the centre. -/
theorem pull {s : k ⟶ S} {f : Y ⟶ S} (C : Bubble s f)
    {a : U ⟶ S} {u : k ⟶ U} {b : W ⟶ Y} {g : W ⟶ U}
    (hs : IsPullback u (𝟙 _) a s) (hf : IsPullback b g f a) :
    ∃ D : Bubble u g, D.tail ≫ b = C.tail := by
  have hu : u ≫ a = s := hs.w.trans (Category.id_comp _)
  obtain ⟨i, hi, hi'⟩ := hf.exists_lift (a ≫ C.main) (𝟙 _)
    (by rw [Category.assoc, C.section_eq, Category.comp_id, Category.id_comp])
  obtain ⟨j, hj, hj'⟩ := hf.exists_lift C.tail (π ≫ u)
    (by rw [C.tail_eq, Category.assoc, hu])
  have hI : IsPullback a i C.main b := by
    apply IsPullback.of_bot _ hi.symm hf
    rw [hi', C.section_eq]
    exact IsPullback.of_vert_isIso (CommSq.mk (by simp))
  have hJ : IsPullback (𝟙 _) j C.tail b := by
    apply IsPullback.of_bot _ (by rw [Category.id_comp,hj]) hf
    rw [hj', C.tail_eq]
    exact (IsPullback.of_horiz_isIso (CommSq.mk (by simp))).paste_vert hs.flip
  have hM : IsPullback u o₀ i j := by
    apply IsPullback.of_bot _ _ hJ.flip
    · rw [Category.comp_id, hi]
      simpa only [Category.id_comp] using (hs.flip.paste_horiz C.meet.flip).flip
    apply hf.hom_ext
    · rw [Category.assoc, hi, ← Category.assoc, hu, Category.assoc, hj, C.meet.w]
    rw [Category.assoc, hi', Category.comp_id, Category.assoc, hj',
      ← Category.assoc, origin_ground, Category.id_comp]
  refine ⟨⟨i, j, MorphismProperty.of_isPullback hI C.closed_main,
    MorphismProperty.of_isPullback hJ C.closed_tail, hi', hj', hM, ?_⟩, hj⟩
  apply Set.eq_univ_of_forall
  intro x
  have hh := C.cover.symm.le (Set.mem_univ (b x))
  rcases hh with ⟨z,hz⟩ | ⟨z,hz⟩
  · obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback hI z x hz
    exact Or.inl ⟨w, hw⟩
  obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback hJ z x hz
  exact Or.inr ⟨w, hw⟩

end Bubble

end WP.AlgebraicGeometry.MarkedCurves.SepTree
