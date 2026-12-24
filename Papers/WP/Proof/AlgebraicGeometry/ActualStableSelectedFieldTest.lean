import Papers.WP.Proof.AlgebraicGeometry.ActualStableRationalFourSubset
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalFourComponentCriterion
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! Detecting the image of a family of selected charts on geometric points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n m : ℕ} {T : Scheme.{0}} {K : Type} [Field K]

/-- A field extension can only increase the set of automorphisms. -/
theorem at_descends (i : Fin m ↪ Fin n) (D : StableMarkedCurveFamily T g n)
    (y : Spec (CommRingCat.of K) ⟶ T) {L : Type} [Field L]
    (z : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (h : At i D (z ≫ y)) : At i D y := by
  let P := actualPrestableSelectedMarks i (cartesianStableFamily D y)
  let : Flat z := by
    obtain ⟨f, rfl⟩ := Spec.map_surjective z
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.Flat.of_isField (Field.toIsField K) f.hom)
  let : Surjective z := ⟨fun w => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ w⟩⟩
  let : QuasiCompact z := by
    obtain ⟨f, rfl⟩ := Spec.map_surjective z
    infer_instance
  let : Finite (MarkedFamilyIso (pullback.snd P.projection z) (pullback.snd P.projection z)
      (fibreMarks P z) (fibreMarks P z)) := (at_pullback_iff i D y z).mpr h
  let f : MarkedFamilyIso P.projection P.projection P.marks P.marks →
      MarkedFamilyIso (pullback.snd P.projection z) (pullback.snd P.projection z)
        (fibreMarks P z) (fibreMarks P z) :=
    fun a => a.cartesian z P.section_eq P.section_eq
  refine Finite.of_injective f ?_
  intro a b hab
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply (cancel_epi (pullback.fst P.projection z)).mp
  unfold f at hab
  simpa only [MarkedFamilyIso.cartesian_hom_fst] using
    congrArg (fun u => u.iso.hom ≫ pullback.fst P.projection z) hab

/-- If every geometric field extension admits some stable selection, a finite
list suffices to find an extension on which a single selection works universally. -/
theorem choose_after (D : StableMarkedCurveFamily T g n)
    (l : Finset (Fin m ↪ Fin n)) [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ T)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L]
      (z : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)),
        ∃ i ∈ l, At i D (z ≫ y)) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L)
      (z : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)),
        ∃ i ∈ l, StaysStable i (cartesianStableFamily D (z ≫ y)) := by
  classical
  induction l using Finset.induction_on generalizing K with
  | empty =>
    obtain ⟨i, hi, _⟩ := h K (𝟙 _)
    exact (Finset.notMem_empty _ hi).elim
  | @insert i l _ ih =>
    by_cases hi : StaysStable i (cartesianStableFamily D y)
    · exact ⟨K, inferInstance, inferInstance, 𝟙 _, i, Finset.mem_insert_self _ _,
        by rw [Category.id_comp]; exact hi⟩
    unfold StaysStable HasFiniteGeometricAutomorphisms at hi
    obtain ⟨L, hi⟩ := not_forall.mp hi
    obtain ⟨_, hi⟩ := not_forall.mp hi
    obtain ⟨_, hi⟩ := not_forall.mp hi
    obtain ⟨z, hi⟩ := not_forall.mp hi
    have hl (M : Type) [Field M] [IsAlgClosed M]
        (w : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of L)) :
        ∃ j ∈ l, At j D (w ≫ z ≫ y) := by
      obtain ⟨j, hj, hj'⟩ := h M (w ≫ z)
      rw [Category.assoc] at hj'
      rcases Finset.mem_insert.mp hj with rfl | hmem
      · exact (hi ((at_pullback_iff _ D y z).mpr (at_descends _ D _ w hj'))).elim
      exact ⟨j, hmem, hj'⟩
    obtain ⟨M, _, _, w, j, hj, hj'⟩ := ih (z ≫ y) hl
    exact ⟨M, inferInstance, inferInstance, w ≫ z, j, Finset.mem_insert_of_mem hj,
      by rw [Category.assoc]; exact hj'⟩

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
