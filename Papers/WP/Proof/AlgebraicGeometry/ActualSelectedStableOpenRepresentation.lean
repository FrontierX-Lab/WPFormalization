import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedSingleChart

/-! Iterating the smooth marked complement of the universal curve of a represented locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

open StableMarkedFamilyOver NodalFreshMark

local notation "ground" => Spec (CommRingCat.of ℂ)
private abbrev Objects (g n : ℕ) := StableMarkedFamilyOver ground g n

variable {g n m : ℕ} {i : Fin m ↪ Fin n} {Y : Objects g n}

theorem Single.start (hp : LocallyOfFinitePresentation Y.ground)
    (h : ∀ {T : Scheme.{0}} (q : T ⟶ ground) (D : StableMarkedCurveFamily T g n),
      ∃ P : Over (pullback q Y.ground),
        Nonempty ((actualStableChartComparison q Y.ground D Y.family).obj.RepresentableBy P) ∧
        IsIso (P.hom ≫ pullback.fst q Y.ground)) :
    Single (Function.Embedding.refl _) Y := by
  refine ⟨hp, fun K _ _ y => Y.family.stable K y, ?_⟩
  intro T q D _
  obtain ⟨P, ⟨e⟩, he⟩ := h q D
  exact ⟨P.left, MarkedChartSpan.represented e, MarkedChartSpan.represented_universal e, he⟩

/-- A single chart represents the selected stable locus, as an open subscheme of each
test scheme, with an isomorphism when the chosen marks already ensure stability. -/
theorem Single.represents (h : Single i Y) (hr : 2 < 2 * g + n)
    {T : Scheme.{0}} (q : T ⟶ ground) (D : StableMarkedCurveFamily T g n) :
    ∃ P : Over (pullback q Y.ground),
      Nonempty ((actualStableChartComparison q Y.ground D Y.family).obj.RepresentableBy P) ∧
      let p := P.hom ≫ pullback.fst q Y.ground
      IsOpenImmersion p ∧ Etale p ∧ (StaysStable i D → IsIso p) ∧
        ∀ {V : Scheme.{0}} (s : V ⟶ T),
          StaysStable i (cartesianStableFamily D s) ↔ Set.range s ⊆ Set.range p := by
  have := h.presented
  obtain ⟨P, ⟨e⟩, hfp⟩ :=
    exists_actualStableChartPullback_finitePresentation q Y.ground D Y.family hr
  let C := MarkedChartSpan.represented e
  have hc : C.Universal := MarkedChartSpan.represented_universal e
  have : LocallyOfFinitePresentation C.left := hfp
  have ho : IsOpenImmersion C.left := h.open_immersion C hc
  refine ⟨P, ⟨e⟩, ho, inferInstanceAs (Etale C.left), ?_, fun s => h.exact_image C hc s⟩
  intro hD
  obtain ⟨R, B, hb, hB⟩ := h.classify q D hD
  obtain ⟨k, hk, _⟩ := C.exists_iso B hc hb
  change IsIso C.left
  rw [← hk]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
