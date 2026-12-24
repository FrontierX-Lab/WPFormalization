import Papers.WP.Proof.AlgebraicGeometry.ActualStableIrreducibleGenusOneEtaleAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartInfinitesimalCondition
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedFinitePresentation

/-! Images of representable étale charts with irreducible geometric fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

namespace MarkedChartSpan

variable {q p G F} (C : MarkedChartSpan q p G F W)

/-- The geometric points over a point in the image all have irreducible fibre. -/
theorem irreducible_of_image [LocallyOfFiniteType C.left]
    (hF : ActualMarkedIrreducibleFibres F)
    {K : Type} [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ T)
    (hy : y (IsLocalRing.closedPoint K) ∈ Set.range C.left) :
    IrreducibleSpace ↥(pullback G.prestable.projection y) := by
  obtain ⟨z, hz⟩ := hy
  obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := C.left) (g := y)
    z (IsLocalRing.closedPoint K) hz
  let : Surjective (pullback.snd C.left y) := ⟨fun _ => ⟨w, Subsingleton.elim _ _⟩⟩
  obtain ⟨u, hu⟩ := exists_geometricPoint_lift (pullback.snd C.left y) K (𝟙 _)
  have e := C.irreducible_field hF (u ≫ pullback.fst C.left y)
  rw [Category.assoc, pullback.condition, ← Category.assoc, hu, Category.id_comp] at e
  exact e

end MarkedChartSpan

/-- The pullback of a locally finitely presented chart of the original stack admits
a locally finitely presented representative over every complex family. -/
theorem exists_actualStableChartPullback_finitePresentation (hRange : 2 < 2 * g + n)
    [LocallyOfFinitePresentation p] :
    ∃ Y : Over (pullback q p),
      Nonempty ((actualStableChartComparison q p G F).obj.RepresentableBy Y) ∧
      LocallyOfFinitePresentation (Y.hom ≫ pullback.fst q p) := by
  obtain ⟨Y, e, _, ht, _, _⟩ := exists_actualStableMarkedRepresentative_finitePresentation
    (cartesianStableFamily G (pullback.fst q p)) (cartesianStableFamily F (pullback.snd q p))
    (pullback.fst q p ≫ q) hRange
  exact ⟨Y, e, by infer_instance⟩

namespace NodalFreshMark

variable {m : ℕ} (B : Bool → Scheme.{0}) (b : ∀ i, B i ⟶ ground)
    (A : ∀ i, StableMarkedCurveFamily (B i) 1 m)
    (h : JointIrreducibleAtlas B b A)
    (r : T ⟶ ground) (D : StableMarkedCurveFamily T 1 m)
    (Y : Bool → Scheme.{0}) (C : ∀ i, MarkedChartSpan r (b i) D (A i) (Y i))

include h in
/-- Universal pairs of étale comparisons have precisely the irreducible locus as
their joint image, detected by arbitrary maps of schemes. -/
theorem irreducible_iff (hc : ∀ i, (C i).Universal) (he : ∀ i, Etale (C i).left)
    (s : S ⟶ T) :
    ActualMarkedIrreducibleFibres (cartesianStableFamily D s) ↔
    Set.range s ⊆ ⋃ i, Set.range (C i).left := by
  constructor
  · intro hD
    obtain ⟨U, E, hu, _, hs⟩ := h.2 (s ≫ r) (cartesianStableFamily D s) hD
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, z, hz⟩ := hs x
    obtain ⟨f, hf⟩ := (C i).universal_pullback_left s (E i) (hc i) (hu i)
    refine Set.mem_iUnion.mpr ⟨i, f z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hf.w, Scheme.Hom.comp_apply, hz]
  intro hs K hK hAlg y
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs ⟨y (IsLocalRing.closedPoint K), rfl⟩)
  let e := iteratedPullbackIso D.prestable.projection s y
  have := he i
  have := (C i).irreducible_of_image (h.1 i) (y ≫ s) hi
  exact Function.Surjective.irreducibleSpace e.inv.continuous e.inv.homeomorph.surjective

end NodalFreshMark
end WP.AlgebraicGeometry.MarkedCurves
