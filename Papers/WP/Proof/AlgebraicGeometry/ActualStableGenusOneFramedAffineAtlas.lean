import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineMarkedCover

/-! A finite affine genus-one chart family with simultaneous algebraic
frames for every marked cotangent. Its image on arbitrary complex tests
is the geometric irreducibility open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

open WP.Geometry.SectionConormal

theorem exists_genusOne_framed_affine_atlas (n : ℕ) (hn : 1 ≤ n) :
    ∃ (K : Type) (_ : Fintype K) (U : K → Scheme.{0}) (u : ∀ i, U i ⟶ ground)
      (H : ∀ i, StableMarkedCurveFamily (U i) 1 n),
      (∀ i, IsAffine (U i)) ∧ (∀ i, LocallyOfFinitePresentation (u i)) ∧
      (∀ i, Nonempty (∀ j, unit (U i) ≅ markedCotangent (H i) j)) ∧
      ∀ {R : Scheme.{0}} (r : R ⟶ ground) (D : StableMarkedCurveFamily R 1 n),
        ∃ (Y : K → Scheme.{0}) (E : ∀ i, MarkedChartSpan r (u i) D (H i) (Y i)),
          (∀ i, (E i).Universal) ∧ (∀ i, Etale (E i).left) ∧
          ∀ {X : Scheme.{0}} (s : X ⟶ R),
            ActualMarkedIrreducibleFibres (cartesianStableFamily D s) ↔
            Set.range s ⊆ ⋃ i, Set.range (E i).left := by
  obtain ⟨B, b, A, h, hp⟩ := NodalFreshMark.exists_compactAtlas hn
  let _ : ∀ i, CompactSpace (B i) := fun i => (hp i).2
  let _ : ∀ i, LocallyOfFinitePresentation (b i) := fun i => (hp i).1
  choose J fj V t ha ho hc' ht using fun i => exists_finite_marked_frame_cover (A i)
  let _ : ∀ i, Fintype (J i) := fj
  let K := Σ i, J i
  refine ⟨K, inferInstanceAs (Fintype (Σ i, J i)), fun k => V k.1 k.2,
    fun k => t k.1 k.2 ≫ b k.1, fun k => cartesianStableFamily (A k.1) (t k.1 k.2),
    fun k => ha _ _, ?_, fun k => ht _ _, ?_⟩
  · intro k
    have := ho k.1 k.2
    infer_instance
  intro R r D
  choose Y hy using fun i => exists_actualStableChartPullback_finitePresentation r (b i)
    D (A i) (by omega)
  let e (i : Bool) := (hy i).1.some
  let C (i : Bool) := MarkedChartSpan.represented (e i)
  have hc (i : Bool) : (C i).Universal := MarkedChartSpan.represented_universal (e i)
  have he (i : Bool) : Etale (C i).left := by
    have : LocallyOfFinitePresentation (C i).left := (hy i).2
    apply (C i).etale_of_irreducible_tests (hc i) (h.1 i)
    intro X s hX
    obtain ⟨U, E, hu, ht, _⟩ := h.2 (s ≫ r) (cartesianStableFamily D s) hX
    exact ⟨U i, E i, hu i, ht i⟩
  let E (k : K) := (C k.1).restrictRight (t k.1 k.2)
  refine ⟨fun k => pullback (C k.1).right (t k.1 k.2), E,
    fun k => (C k.1).restrictRight_universal _ (hc k.1), ?_, ?_⟩
  · intro k
    have := he k.1
    have := ho k.1 k.2
    exact (C k.1).restrictRight_etale _
  intro X s
  have hu : (⋃ k, Set.range (E k).left) = ⋃ i, Set.range (C i).left := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨i, j⟩, hx⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i, ((C i).restrictRight_range (t i) (hc' i)) ▸
        Set.mem_iUnion.mpr ⟨j, hx⟩⟩
    intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    rw [← (C i).restrictRight_range (t i) (hc' i)] at hi
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i, j⟩, hj⟩
  rw [hu]
  exact NodalFreshMark.irreducible_iff B b A h r D (fun i => (Y i).left) C hc he s

end WP.AlgebraicGeometry.MarkedCurves
