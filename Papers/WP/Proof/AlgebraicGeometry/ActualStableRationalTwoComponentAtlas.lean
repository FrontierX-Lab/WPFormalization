import Papers.WP.Proof.AlgebraicGeometry.ActualStableRationalTwoComponentImage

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

/-- The finite family of genus-zero charts indexed by four surviving labels covers
exactly the locus with at most two geometric components on every test scheme. -/
theorem two_component_atlas (hn : 4 ≤ n) :
    ∃ Z : (Fin 4 ↪ Fin n) → StableMarkedFamilyOver ground 0 n,
      (∀ i, LocallyOfFinitePresentation (Z i).ground ∧ TwoComponents (Z i).family) ∧
      ∀ {S : Scheme.{0}} (q : S ⟶ ground) (D : StableMarkedCurveFamily S 0 n),
        ∃ P : ∀ i, Over (pullback q (Z i).ground),
          (∀ i, Nonempty ((actualStableChartComparison q (Z i).ground D
            (Z i).family).obj.RepresentableBy (P i))) ∧
          let p := fun i => (P i).hom ≫ pullback.fst q (Z i).ground
          (∀ i, IsOpenImmersion (p i) ∧ Etale (p i) ∧ (StaysStable i D → IsIso (p i))) ∧
          (∀ {V : Scheme.{0}} (s : V ⟶ S),
            TwoComponents (cartesianStableFamily D s) ↔ Set.range s ⊆ ⋃ i, Set.range (p i)) ∧
          (TwoComponents D → ∀ x : S, ∃ (i : Fin 4 ↪ Fin n) (z : (P i).left), p i z = x) := by
  choose Z hZ using fun j : Fin 4 ↪ Fin n => four_subset j
  refine ⟨Z, fun i => ⟨(hZ i).presented, (two_iff _ hn).mpr ?_⟩, ?_⟩
  · intro L _ _ y
    exact ⟨i, (hZ i).stable L y⟩
  intro S q D
  choose P hp using fun j => (hZ j).represents (by omega) q D
  let p (i : Fin 4 ↪ Fin n) := (P i).hom ≫ pullback.fst q (Z i).ground
  have H := fun {V : Scheme.{0}} (s : V ⟶ S) =>
    selected_iff_joint D (fun i => (P i).left) p (fun i _ s => (hp i).2.2.2.2 s) s
  refine ⟨P, fun i => (hp i).1,
    fun i => ⟨(hp i).2.1, (hp i).2.2.1, (hp i).2.2.2.1⟩,
    fun s => (two_iff _ hn).trans (H s), ?_⟩
  intro hD x
  have hs : Set.range (𝟙 S) ⊆ ⋃ i, Set.range (p i) := by
    apply (H (𝟙 S)).mp
    intro L _ _ y
    obtain ⟨i, hi⟩ := (two_iff _ hn).mp hD L y
    exact ⟨i, (at_pullback_iff i D _ y).mpr (by rw [Category.comp_id]; exact hi)⟩
  exact Set.mem_iUnion.mp (hs ⟨x, rfl⟩)

/-- The same image is represented by an actual open on every family, with the
criterion tested on arbitrary changes of base. -/
theorem two_component_open (hn : 4 ≤ n) (q : T ⟶ ground)
    (D : StableMarkedCurveFamily T 0 n) :
    ∃ U : T.Opens, ∀ {V : Scheme.{0}} (s : V ⟶ T),
      TwoComponents (cartesianStableFamily D s) ↔ Set.range s ⊆ U := by
  obtain ⟨Z, _, h⟩ := two_component_atlas hn
  obtain ⟨P, _, hp, hs, _⟩ := h q D
  let p (i : Fin 4 ↪ Fin n) := (P i).hom ≫ pullback.fst q (Z i).ground
  refine ⟨⟨⋃ i, Set.range (p i), isOpen_iUnion ?_⟩, hs⟩
  intro i
  have : IsOpenImmersion (p i) := (hp i).1
  exact (p i).isOpenEmbedding.isOpen_range

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
